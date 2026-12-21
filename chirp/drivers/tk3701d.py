# SPDX-License-Identifier: GPL-3.0-or-later
"""Experimental Kenwood TK-3701D read-only CHIRP driver, v0.3.0.

Radio-to-PC cloning and offline image inspection only. No configuration
write commands are implemented. Layout was tested on two 128 KiB
TK-3701D dumps. Three zone views share one read-only image. General settings (VOX, squelch, PTT tones), channel
scan/VOX flags and BCL are decoded from KPG-202D's field accessors.
The two samples have identical decoded configuration, so the settings still
require independent verification on a radio with deliberately changed
settings. Upload/edit remains blocked.
"""

import hashlib
import hmac
import logging
import struct
import time

from chirp import chirp_common, directory, errors, memmap
from chirp.settings import (RadioSettings, RadioSettingGroup, RadioSetting,
                            RadioSettingValueString)

LOG = logging.getLogger(__name__)
DRIVER_VERSION = "0.3.0"
IMAGE_SIZE = 0x20000
ZONE_TABLE = 0x10000
ZONE_HEADER = 0xA0
RECORD_SIZE = 0x60
NUM_ZONES = 3
CHANNELS_PER_ZONE = 16
MODEL_SIGNATURE = b"PTK3701D"
MODEL_SIGNATURE_OFFSET = 0x0980
TONE_TABLE = 0xE800
TONE_TABLE_COUNT = 38
# Cross-checked against the KPG-202D Common ID field mapping (property
# 0x015D); both its reader and editor access record byte 0x4E.
# Independent on-radio verification is still pending.
COMMON_ID_OFFSET = 0x4E
BOUNDARIES = (
    0x0000, 0x0060, 0x02E0, 0x0600, 0x0610, 0x0620,
    0x0640, 0x0660, 0x06C0, 0x0700, 0x0740, 0x0780,
    0x0980, 0x0990, 0x09A0, 0x09F0, 0x0AF0, 0x0CD0,
    0x10C0, 0x10D0, 0x1110, 0x1150, 0x1190, 0x11D0,
    0x1210, 0x1410, 0x1430, 0x1530, 0x1630, 0x1A30,
    0x1C40, 0x2000,
)
PLAIN_MAGIC = b"\xaa\xaa\x00\x00\x00\x00"
CRYPT_MAGIC = b"\xaa\xaa\x00\x04\x00\x00"
READ_COMMANDS = {0x0011, 0x0053, 0x0051}

# DES is used only for interoperability with this legacy radio protocol.
# All of the tables below are standard DES permutations and S-boxes.
_IP = (
    58,50,42,34,26,18,10,2,60,52,44,36,28,20,12,4,
    62,54,46,38,30,22,14,6,64,56,48,40,32,24,16,8,
    57,49,41,33,25,17,9,1,59,51,43,35,27,19,11,3,
    61,53,45,37,29,21,13,5,63,55,47,39,31,23,15,7,
)
_FP = (
    40,8,48,16,56,24,64,32,39,7,47,15,55,23,63,31,
    38,6,46,14,54,22,62,30,37,5,45,13,53,21,61,29,
    36,4,44,12,52,20,60,28,35,3,43,11,51,19,59,27,
    34,2,42,10,50,18,58,26,33,1,41,9,49,17,57,25,
)
_E = (
    32,1,2,3,4,5,4,5,6,7,8,9,8,9,10,11,12,13,
    12,13,14,15,16,17,16,17,18,19,20,21,20,21,22,23,24,25,
    24,25,26,27,28,29,28,29,30,31,32,1,
)
_P = (
    16,7,20,21,29,12,28,17,1,15,23,26,5,18,31,10,
    2,8,24,14,32,27,3,9,19,13,30,6,22,11,4,25,
)
_PC1 = (
    57,49,41,33,25,17,9,1,58,50,42,34,26,18,
    10,2,59,51,43,35,27,19,11,3,60,52,44,36,
    63,55,47,39,31,23,15,7,62,54,46,38,30,22,
    14,6,61,53,45,37,29,21,13,5,28,20,12,4,
)
_PC2 = (
    14,17,11,24,1,5,3,28,15,6,21,10,23,19,12,4,
    26,8,16,7,27,20,13,2,41,52,31,37,47,55,30,40,
    51,45,33,48,44,49,39,56,34,53,46,42,50,36,29,32,
)
_SHIFTS = (1,1,2,2,2,2,2,2,1,2,2,2,2,2,2,1)
_S = (
    (14,4,13,1,2,15,11,8,3,10,6,12,5,9,0,7,
     0,15,7,4,14,2,13,1,10,6,12,11,9,5,3,8,
     4,1,14,8,13,6,2,11,15,12,9,7,3,10,5,0,
     15,12,8,2,4,9,1,7,5,11,3,14,10,0,6,13),
    (15,1,8,14,6,11,3,4,9,7,2,13,12,0,5,10,
     3,13,4,7,15,2,8,14,12,0,1,10,6,9,11,5,
     0,14,7,11,10,4,13,1,5,8,12,6,9,3,2,15,
     13,8,10,1,3,15,4,2,11,6,7,12,0,5,14,9),
    (10,0,9,14,6,3,15,5,1,13,12,7,11,4,2,8,
     13,7,0,9,3,4,6,10,2,8,5,14,12,11,15,1,
     13,6,4,9,8,15,3,0,11,1,2,12,5,10,14,7,
     1,10,13,0,6,9,8,7,4,15,14,3,11,5,2,12),
    (7,13,14,3,0,6,9,10,1,2,8,5,11,12,4,15,
     13,8,11,5,6,15,0,3,4,7,2,12,1,10,14,9,
     10,6,9,0,12,11,7,13,15,1,3,14,5,2,8,4,
     3,15,0,6,10,1,13,8,9,4,5,11,12,7,2,14),
    (2,12,4,1,7,10,11,6,8,5,3,15,13,0,14,9,
     14,11,2,12,4,7,13,1,5,0,15,10,3,9,8,6,
     4,2,1,11,10,13,7,8,15,9,12,5,6,3,0,14,
     11,8,12,7,1,14,2,13,6,15,0,9,10,4,5,3),
    (12,1,10,15,9,2,6,8,0,13,3,4,14,7,5,11,
     10,15,4,2,7,12,9,5,6,1,13,14,0,11,3,8,
     9,14,15,5,2,8,12,3,7,0,4,10,1,13,11,6,
     4,3,2,12,9,5,15,10,11,14,1,7,6,0,8,13),
    (4,11,2,14,15,0,8,13,3,12,9,7,5,10,6,1,
     13,0,11,7,4,9,1,10,14,3,5,12,2,15,8,6,
     1,4,11,13,12,3,7,14,10,15,6,8,0,5,9,2,
     6,11,13,8,1,4,10,7,9,5,0,15,14,2,3,12),
    (13,2,8,4,6,15,11,1,10,9,3,14,5,0,12,7,
     1,15,13,8,10,3,7,4,12,5,6,11,0,14,9,2,
     7,11,4,1,9,12,14,2,0,6,10,13,15,3,5,8,
     2,1,14,7,4,10,8,13,15,12,9,0,3,5,6,11),
)


def _perm(value, bits, positions):
    result = 0
    for pos in positions:
        result = (result << 1) | ((value >> (bits - pos)) & 1)
    return result


# Precompute S-box + P permutation for the eight parallel substitutions.
_SP = tuple(tuple(_perm(box[((value & 32) >> 4 | (value & 1)) * 16
                            + ((value >> 1) & 15)] << (28 - boxno * 4),
                        32, _P)
                  for value in range(64))
            for boxno, box in enumerate(_S))


class _DES:
    def __init__(self, key):
        if len(key) != 8:
            raise ValueError("Invalid DES key length")
        selected = _perm(int.from_bytes(key, "big"), 64, _PC1)
        c, d = selected >> 28, selected & 0xFFFFFFF
        self.keys = []
        for amount in _SHIFTS:
            c = ((c << amount) | (c >> (28 - amount))) & 0xFFFFFFF
            d = ((d << amount) | (d >> (28 - amount))) & 0xFFFFFFF
            self.keys.append(_perm((c << 28) | d, 56, _PC2))

    def _block(self, block, subkeys):
        start = _perm(int.from_bytes(block, "big"), 64, _IP)
        l, r = start >> 32, start & 0xFFFFFFFF
        for key in subkeys:
            x = _perm(r, 32, _E) ^ key
            f = 0
            for i, table in enumerate(_SP):
                f |= table[(x >> (42 - i * 6)) & 63]
            l, r = r, l ^ f
        return _perm((r << 32) | l, 64, _FP).to_bytes(8, "big")

    def _crypt(self, data, subkeys):
        if len(data) % 8:
            raise ValueError("DES input must be block-aligned")
        return b"".join(self._block(data[i:i+8], subkeys)
                        for i in range(0, len(data), 8))

    def encrypt(self, data):
        return self._crypt(data, self.keys)

    def decrypt(self, data):
        return self._crypt(data, self.keys[::-1])


def _cipher(key):
    # Self-contained fallback makes the bundled macOS CHIRP app usable
    # even when PyCryptodome is not installed inside that application.
    try:
        from Crypto.Cipher import DES
    except ImportError:
        return _DES(key)
    return DES.new(key, DES.MODE_ECB)


def _derive_key(first, second):
    a = hashlib.md5(first).digest()
    b = hashlib.md5(second).digest()
    return hashlib.md5(bytes(x ^ y for x, y in zip(a, b))).digest()


def _make_body(command, payload):
    return struct.pack(">HBB6xH", command, 1, 1, len(payload)) + payload


def _parse_response(body, command):
    if len(body) < 12:
        raise errors.RadioError("Short response body")
    received, status, _, length = struct.unpack_from(">HBB6xH", body)
    if received != command:
        raise errors.RadioError(
            "Unexpected response to command 0x%04X" % command)
    if status != 0x10:
        raise errors.RadioError(
            "Radio rejected command 0x%04X (status 0x%02X)"
            % (command, status))
    if length > len(body) - 12:
        raise errors.RadioError("Invalid response data length")
    return body[12:12+length]


class _ReadSession:
    """Only session setup and configuration read commands are permitted."""
    def __init__(self, pipe):
        self.pipe = pipe
        self.cipher = None

    def _read_exact(self, size):
        result = bytearray()
        while len(result) < size:
            chunk = self.pipe.read(size - len(result))
            if not chunk:
                raise errors.RadioError(
                    "Timeout reading radio (%d/%d bytes)"
                    % (len(result), size))
            result.extend(chunk)
        return bytes(result)

    def _exchange(self, command, payload=b"", encrypted=False):
        if encrypted:
            if command not in READ_COMMANDS or self.cipher is None:
                raise errors.RadioError("Only validated read commands allowed")
            magic = CRYPT_MAGIC
        else:
            if command not in (0x0002, 0x0010, 0x0058, 0x0003, 0x0004):
                raise errors.RadioError("Unknown session command")
            magic = PLAIN_MAGIC
        body = _make_body(command, payload)
        if encrypted:
            body += bytes((-len(body)) % 8)
            body = self.cipher.encrypt(body)
        wire = magic + struct.pack(">H", len(body)) + body
        self.pipe.write(wire)
        self.pipe.flush()
        header = self._read_exact(8)
        if header[:6] != magic:
            raise errors.RadioError(
                "Unexpected frame header for 0x%04X" % command)
        length = int.from_bytes(header[6:8], "big")
        if not 12 <= length <= 1024 or (encrypted and length % 8):
            raise errors.RadioError("Invalid frame length")
        response = self._read_exact(length)
        if encrypted:
            response = self.cipher.decrypt(response)
        return _parse_response(response, command)

    def enter(self):
        p = self.pipe
        p.baudrate = 9600
        p.bytesize = 8
        p.parity = "N"
        p.stopbits = 2
        p.timeout = 1.5
        p.write_timeout = 2
        p.xonxoff = False
        p.rtscts = False
        p.dsrdtr = False
        p.dtr = True
        p.rts = False
        time.sleep(0.5)
        p.reset_input_buffer()
        p.write(b"PROGRAM")
        p.flush()
        if self._read_exact(1) != b"\x16":
            raise errors.RadioError("No SYN. Power-cycle the radio and retry.")
        p.baudrate = 19200
        p.timeout = 0.1
        deadline = time.monotonic() + 3
        while time.monotonic() < deadline:
            if p.read(1) == b"\x06":
                break
        else:
            raise errors.RadioError("No ACK after baud rate change")
        p.timeout = 1.5
        self._exchange(0x0002, b"\x02\x00\x00\x00")
        p.baudrate = 38400
        time.sleep(0.05)
        ident = self._exchange(0x0010)
        if not ident.startswith(b"PTK3701D") or len(ident) != 16:
            raise errors.RadioError("Not a recognized Kenwood TK-3701D")
        session_data = self._exchange(0x0058)
        if len(session_data) != 36 or (
                sum(session_data[:32]) & 255) != session_data[35]:
            raise errors.RadioError("Invalid session data checksum/length")
        challenge_data = self._exchange(0x0003, bytes(4))
        if len(challenge_data) != 12:
            raise errors.RadioError("Unexpected session challenge length")
        challenge = challenge_data[4:12]
        key = _derive_key(session_data[:32], challenge)
        response = hmac.new(key, challenge, hashlib.md5).digest()
        self._exchange(0x0004, response)
        self.cipher = _cipher(_derive_key(key, response)[-8:])
        if len(self._exchange(0x0011, encrypted=True)) != 16:
            raise errors.RadioError("Unexpected encrypted identification")

    def download(self, progress):
        image = bytearray()
        for start, end in zip(BOUNDARIES, BOUNDARIES[1:]):
            for addr in range(start, end, 128):
                length = min(128, end - addr)
                result = self._exchange(
                    0x0053, struct.pack(">IHH", addr, 0, length), True)
                if len(result) != length + 9:
                    raise errors.RadioError(
                        "Short memory block at 0x%04X" % addr)
                chunk = result[8:8+length]
                if (sum(chunk) & 255) != result[8+length]:
                    raise errors.RadioError("Checksum error at 0x%04X" % addr)
                if len(image) != addr:
                    raise errors.RadioError("Unexpected image offset")
                image.extend(chunk)
                progress(len(image))
        if len(image) != 0x2000:
            raise errors.RadioError("Incomplete first memory region")
        for index in range(480):
            addr = 0x2000 + index * 256
            result = self._exchange(0x0051, struct.pack(">H2x", index), True)
            if len(result) < 5 or int.from_bytes(result[:2], "big") != index:
                raise errors.RadioError("Invalid block index %d" % index)
            if len(result) == 264 and result[2] == 1:
                chunk = result[4:260]
                if (sum(chunk) & 255) != result[263]:
                    raise errors.RadioError("Checksum error in block %d" % index)
            elif len(result) == 8 and result[2] == 0x10:
                chunk = bytes([result[4]]) * 256
            else:
                raise errors.RadioError("Unsupported block format %d" % index)
            if len(image) != addr:
                raise errors.RadioError("Unexpected block offset")
            image.extend(chunk)
            progress(len(image))
        if len(image) != IMAGE_SIZE:
            raise errors.RadioError("Incomplete configuration image")
        return bytes(image)


def _u16(data, offset):
    return struct.unpack_from("<H", data, offset)[0]


def _u32(data, offset):
    return struct.unpack_from("<I", data, offset)[0]


def _name(data):
    return data.split(b"\x00", 1)[0].split(b"\xff", 1)[0].decode(
        "ascii", errors="replace").strip()


def _parse_channels(data):
    """Return records indexed by flattened (zone-1)*16+channel.

    This preview accepts only the observed three-zone pointer layout,
    two known mode encodings, and coherent records. Unsupported layouts
    fail closed rather than inventing memory values.
    """
    if len(data) != IMAGE_SIZE:
        raise errors.RadioError("Expected a 131072-byte TK-3701D image")
    records = {}
    ranges = []
    zones = 0
    for zi in range(NUM_ZONES):
        ptr = _u32(data, ZONE_TABLE + zi*4)
        if ptr == 0xFFFFFFFF:
            continue
        if ptr < 0x103F0 or ptr + ZONE_HEADER > len(data):
            raise errors.RadioError("Unexpected zone pointer %d" % (zi+1))
        if _u16(data, ptr) != zi+1:
            raise errors.RadioError("Unexpected zone identifier %d" % (zi+1))
        count = _u16(data, ptr+5)
        if not 0 <= count <= CHANNELS_PER_ZONE:
            raise errors.RadioError("Unsupported channel count in zone %d" % (zi+1))
        end = ptr + ZONE_HEADER + count*RECORD_SIZE
        if end > len(data) or any(
                ptr < old_end and old_start < end for old_start, old_end in ranges):
            raise errors.RadioError("Invalid or overlapping zone records")
        ranges.append((ptr, end))
        zones += 1
        zone_label = _name(data[ptr+7:ptr+7+16]) or "ZONE %d" % (zi+1)
        for ri in range(count):
            offset = ptr + ZONE_HEADER + ri*RECORD_SIZE
            rec = data[offset:offset+RECORD_SIZE]
            channel = _u16(rec, 0)
            if not 1 <= channel <= CHANNELS_PER_ZONE:
                raise errors.RadioError("Unsupported channel ID in zone %d" % (zi+1))
            number = zi*CHANNELS_PER_ZONE + channel
            if number in records:
                raise errors.RadioError("Duplicate channel ID")
            rx, tx, rxtone, txtone = struct.unpack_from("<IIHH", rec, 6)
            # Preview is confined to the observed PMR446 data range.
            if not 446000000 <= rx < 446200000:
                raise errors.RadioError("Unsupported receive frequency")
            if tx != 0xFFFFFFFF and not 446000000 <= tx < 446200000:
                raise errors.RadioError("Unsupported transmit frequency")
            modebyte = rec[0x32]
            if modebyte not in (0x44, 0x11):
                raise errors.RadioError("Unsupported mode tag 0x%02X" % modebyte)
            records[number] = (
                zi+1, zone_label, channel, _name(rec[0x50:0x60]),
                rx, tx, rxtone, txtone, modebyte, offset)
    if not zones or not records:
        raise errors.RadioError("No recognized zone/channel records")
    return records


def _frequency_table_number(code, frequency, mode):
    """Validate the stored selector against the documented PMR table."""
    if mode == 0x44 and 1 <= code <= 16:
        expected = 446006250 + (code - 1) * 12500
        label = "A%02d" % code
    elif mode == 0x11 and 1 <= code <= 32:
        expected = (446103125 + (code - 1) * 6250 if code <= 16
                    else 446003125 + (code - 17) * 6250)
        label = "D%02d" % code
    else:
        return None
    return label if expected == frequency else None


def _tone_table_number(data, raw, rx, tx):
    """Return the one-based analogue table number if both values agree."""
    if not 1 <= raw <= TONE_TABLE_COUNT:
        return None
    entry = TONE_TABLE + (raw - 1) * 4
    return raw if (_u16(data, entry), _u16(data, entry + 2)) == (rx, tx) else None


def _readonly_text(group, key, label, value):
    value = chirp_common.sanitize_string(str(value)) or "Not available"
    setting = RadioSetting(
        key, label,
        RadioSettingValueString(0, max(24, len(value)), value, autopad=False))
    setting.value.set_mutable(False)
    group.append(setting)


# KPG-202D property getters and value tables:
# 0x202 (squelch), 0x209..0x20E and 0x2DC (VOX),
# 0x225/0x234/0x235/0x2AE (PTT tones).
# A stored flag of zero represents Enable, not Disable.
def _enabled(bit):
    return "Disabled" if bit else "Enabled"


def _enum(raw, values):
    return values.get(raw, "Unrecognized value (%d)" % raw)


def _number(raw, maximum, suffix="", minimum=0):
    if minimum <= raw <= maximum:
        return "%d%s" % (raw, suffix)
    return "Unrecognized value (%d)" % raw


def _general_settings(data):
    audio = RadioSettingGroup("audio", "Audio / squelch")
    _readonly_text(audio, "squelch_level", "Squelch level",
                   _number(data[0x1150], 9))
    _readonly_text(audio, "ptt_proceed_tone", "PTT proceed tone",
                   _enabled(data[0x4120] & 0x10))
    _readonly_text(audio, "ptt_proceed_delay", "PTT proceed tone delay",
                   "%d ms" % _u16(data, 0x4138))
    _readonly_text(audio, "ptt_release_tone", "PTT release tone",
                   _enabled(data[0x4121] & 1))
    _readonly_text(audio, "tx_tone_level", "Transmit tone level",
                   _enum(data[0x4123], {n: "%d dB" % (-2*(n-3))
                                         for n in range(3, 14)}))

    vox = RadioSettingGroup("vox", "VOX")
    _readonly_text(vox, "vox_function", "VOX function",
                   _enabled(data[0x115E] & 1))
    _readonly_text(vox, "vox_type", "VOX type",
                   _enum((data[0x115E] >> 6) & 1,
                         {0: "Semi-VOX", 1: "VOX"}))
    gain = data[0x1151]
    _readonly_text(vox, "vox_gain", "VOX gain level",
                   "Off" if gain == 0 else _number(gain, 10, minimum=1))
    _readonly_text(vox, "vox_delay", "VOX delay time",
                   _enum(data[0x4151],
                         {6: "0.1 s", 0: "0.3 s", 1: "0.5 s",
                          2: "1.0 s", 3: "1.5 s", 5: "3.0 s"}))
    _readonly_text(vox, "vox_cancel_ptt", "Cancel VOX by PTT",
                   _enabled(data[0x4122] & 2))
    _readonly_text(vox, "vox_proceed_tone", "VOX proceed tone",
                   _enabled(data[0x4122] & 4))
    _readonly_text(vox, "vox_tx_inhibit_rx", "Transmit inhibit while receiving",
                   _enabled(data[0x4122] & 8))
    return audio, vox


def _channel_bitmap(data, zone, offset, bitmap):
    """Use the zone's one-based bitmap base and record's ordinal slot.

    KPG property 0x10A addresses scan-add at 0x700; 0x15E uses a
    separate bitmap at 0x1190 for VOX. Both use a cleared bit to enable.
    Validate the geometry rather than assuming flat CHIRP numbering.
    """
    ptr = _u32(data, ZONE_TABLE + (zone - 1)*4)
    start = _u16(data, ptr + 3)
    count = _u16(data, ptr + 5)
    delta = offset - ptr - ZONE_HEADER
    slot, remainder = divmod(delta, RECORD_SIZE)
    bit = start - 1 + slot
    if remainder or not 1 <= start <= 512 or not 0 <= slot < count:
        return None
    if not 0 <= bit < 512:
        return None
    return bool(data[bitmap + bit//8] & (1 << (bit % 8)))


def _channel_settings(extra, mem, data, zone, offset, mode, rec):
    scan = _channel_bitmap(data, zone, offset, 0x700)
    if scan is not None:
        mem.skip = "S" if scan else ""
        _readonly_text(extra, "scan_add", "Scan add", "No" if scan else "Yes")
    else:
        _readonly_text(extra, "scan_add", "Scan add", "Unknown bitmap index")
    vox = _channel_bitmap(data, zone, offset, 0x1190)
    _readonly_text(extra, "channel_vox", "Channel VOX",
                   "Unknown bitmap index" if vox is None else _enabled(vox))
    # KPG channel property 0x106: BCL uses the low nibble for analog.
    # Do not infer the digital BCL mapping from other digital standards.
    if mode == 0x44:
        bcl = _enum(rec[0x15] & 0x0F,
                    {0: "No", 1: "Carrier only", 2: "Incorrect QT/DQT",
                     3: "Correct QT/DQT"})
        _readonly_text(extra, "compander", "Compander",
                       _enabled(rec[0x31] & 8))
        _readonly_text(extra, "busy_channel_lockout", "Busy channel lockout", bcl)


def _tone(raw):
    if raw in (0xFFFF, 0):
        return (None, None, None)
    if raw & 0xFE00 == 0x2800:
        code = int(format(raw & 0x1FF, "03o"))
        if code in chirp_common.DTCS_CODES:
            return ("DTCS", code, "N")
    if raw / 10.0 in chirp_common.TONES:
        return ("Tone", raw / 10.0, None)
    raise errors.RadioError("Unknown analog tone encoding 0x%04X" % raw)


@directory.register
class TK3701DRadio(chirp_common.CloneModeRadio):
    VENDOR = "Kenwood"
    MODEL = "TK-3701D"
    BAUD_RATE = 9600
    _memsize = IMAGE_SIZE
    _zone_number = None

    @classmethod
    def match_model(cls, filedata, filename):
        # The verified image includes the same model signature as the
        # live identification response. Also require a coherent layout.
        if filedata[MODEL_SIGNATURE_OFFSET:MODEL_SIGNATURE_OFFSET + 8] != MODEL_SIGNATURE:
            return False
        try:
            _parse_channels(filedata)
            return True
        except (errors.RadioError, ValueError, struct.error):
            return False

    @classmethod
    def get_prompts(cls):
        prompts = chirp_common.RadioPrompts()
        prompts.info = (
            "Experimental TK-3701D v0.3.0: read-only preview. "
            "Separate zone views, read-only general and channel settings. "
            "Digital channels are shown as DIG (dPMR) with decoded Common ID. "
            "Common ID still awaits verification against radio announcements. "
            "Do not upload."
        )
        prompts.pre_download = (
            "1. Turn the TK-3701D off.\n"
            "2. Connect its programming cable.\n"
            "3. Turn the radio on, then click OK.\n"
            "4. Power-cycle the radio after the download or any error."
        )
        prompts.pre_upload = "Upload is disabled in this read-only preview."
        return prompts

    def get_features(self):
        rf = chirp_common.RadioFeatures()
        is_parent = self._zone_number is None
        rf.memory_bounds = (1, NUM_ZONES*CHANNELS_PER_ZONE
                            if is_parent else CHANNELS_PER_ZONE)
        rf.has_bank = False
        rf.has_settings = is_parent
        rf.has_sub_devices = is_parent
        rf.has_tuning_step = False
        rf.has_nostep_tuning = True
        rf.has_comment = True
        rf.has_name = True
        rf.has_cross = True
        rf.has_rx_dtcs = True
        rf.has_dtcs = True
        rf.has_dtcs_polarity = True
        rf.can_delete = False
        rf.can_odd_split = True
        rf.valid_modes = ["NFM", "DIG"]
        rf.valid_tmodes = ["", "Tone", "TSQL", "DTCS", "Cross"]
        rf.valid_duplexes = ["", "split", "off"]
        rf.valid_bands = [(446000000, 446200000)]
        rf.valid_tuning_steps = [6.25, 12.5]
        rf.valid_skips = ["", "S"]
        rf.valid_characters = chirp_common.CHARSET_ASCII
        rf.valid_name_length = 19 if is_parent else 16
        return rf

    def process_mmap(self):
        self._channels = _parse_channels(self._mmap.get_packed())

    def get_sub_devices(self):
        if self._zone_number is not None or self._mmap is None:
            return []
        devices = []
        data = self._mmap.get_packed()
        for zone in range(1, NUM_ZONES + 1):
            ptr = _u32(data, ZONE_TABLE + (zone - 1) * 4)
            if ptr == 0xFFFFFFFF:
                continue
            # A single cloned image is shared; no additional serial session.
            sub = type(self)(self._mmap)
            sub._zone_number = zone
            sub.VARIANT = "Zone %d" % zone
            devices.append(sub)
        return devices

    def _flat_number(self, number):
        maximum = (NUM_ZONES * CHANNELS_PER_ZONE if self._zone_number is None
                   else CHANNELS_PER_ZONE)
        if not isinstance(number, int) or not 1 <= number <= maximum:
            raise errors.InvalidMemoryLocation("Invalid TK-3701D channel")
        if self._zone_number is None:
            return number
        return (self._zone_number - 1) * CHANNELS_PER_ZONE + number

    def get_settings(self):
        """Read-only information; do not infer settings from unknown bytes."""
        if self._mmap is None:
            return RadioSettings()
        data = self._mmap.get_packed()
        info = RadioSettingGroup("image_info", "Radio / image information")
        _readonly_text(info, "driver_version", "Driver version", DRIVER_VERSION)
        _readonly_text(info, "access", "Access", "Read only - no upload")
        _readonly_text(info, "model", "Model identification",
                       _name(data[MODEL_SIGNATURE_OFFSET:MODEL_SIGNATURE_OFFSET+8]))
        _readonly_text(info, "model_label", "Stored model name", _name(data[0x620:0x62C]))
        _readonly_text(info, "image_size", "Image size (bytes)", len(data))
        _readonly_text(info, "program_marker", "Programming software marker",
                       _name(data[0x3711:0x3720]))
        _readonly_text(info, "version_marker_a", "Stored version marker A",
                       _name(data[0x36F1:0x36F8]))
        _readonly_text(info, "version_marker_b", "Stored version marker B",
                       _name(data[0x3700:0x3708]))
        _readonly_text(info, "identified_channels", "Configured channels", len(self._channels))
        zones = RadioSettingGroup("zones", "Zones")
        for zone in range(1, NUM_ZONES + 1):
            ptr = _u32(data, ZONE_TABLE + (zone - 1) * 4)
            if ptr == 0xFFFFFFFF:
                continue
            entries = [r for r in self._channels.values() if r[0] == zone]
            label = _name(data[ptr+7:ptr+23]) or "ZONE %d" % zone
            nfm = sum(r[8] == 0x44 for r in entries)
            dig = sum(r[8] == 0x11 for r in entries)
            _readonly_text(zones, "zone%d" % zone, "Zone %d" % zone,
                           "%s | %d analog / %d digital" % (label, nfm, dig))
        diagnostic = RadioSettingGroup("status", "Decoding status")
        _readonly_text(diagnostic, "digital", "Digital Common ID",
                       "Decoded; awaiting radio confirmation")
        _readonly_text(diagnostic, "general", "General and channel settings",
                       "Decoded from KPG; changed-setting radio test pending")
        _readonly_text(diagnostic, "other", "Keys / battery saver / TOT / voice",
                       "Not yet decoded")
        audio, vox = _general_settings(data)
        return RadioSettings(info, audio, vox, zones, diagnostic)

    def set_settings(self, settings):
        raise errors.RadioError("Changing settings is disabled in this read-only preview.")

    def sync_in(self):
        if self._zone_number is not None:
            raise errors.RadioError("Download through the main TK-3701D radio.")
        status = chirp_common.Status()
        status.msg = "Entering TK-3701D programming mode"
        status.max = IMAGE_SIZE
        status.cur = 0
        self.status_fn(status)
        session = _ReadSession(self.pipe)
        try:
            session.enter()

            def progress(count):
                status.msg = "Reading TK-3701D configuration"
                status.cur = count
                self.status_fn(status)

            data = session.download(progress)
            self._mmap = memmap.MemoryMapBytes(data)
            self.process_mmap()
            LOG.info("TK-3701D read completed: %d bytes", len(data))
        except errors.RadioError:
            raise
        except Exception as exc:
            raise errors.RadioError(
                "TK-3701D download failed: %s" % exc) from exc
        finally:
            # CHIRP owns the port. No untested exit command is transmitted.
            session.cipher = None

    def sync_out(self):
        # Keep this as the first and only operation: not a single serial
        # byte may be sent by an upload attempt.
        raise errors.RadioError(
            "Upload disabled: TK-3701D v0.3.0 is a read-only preview.")

    def set_memory(self, memory):
        raise errors.RadioError("Editing is disabled in this read-only preview.")

    def erase_memory(self, number):
        raise errors.RadioError("Deleting is disabled in this read-only preview.")

    def get_memory(self, number):
        flat_number = self._flat_number(number)
        mem = chirp_common.Memory(number=number)
        row = self._channels.get(flat_number)
        if row is None:
            mem.empty = True
            mem.immutable = ["empty"]
            return mem
        (zone, label, channel, name, rx, tx, rxtone, txtone, mode,
         offset) = row
        name = chirp_common.sanitize_string(name or "CH %d" % channel)
        mem.name = (("Z%d %s" % (zone, name))[:19]
                    if self._zone_number is None else name[:16])
        mem.freq = rx
        mem.offset = 0
        if tx == 0xFFFFFFFF:
            mem.duplex = "off"
        elif tx != rx:
            mem.duplex = "split"
            mem.offset = tx
        else:
            mem.duplex = ""
        mem.mode = "NFM" if mode == 0x44 else "DIG"
        mem.tuning_step = 12.5 if mode == 0x44 else 6.25
        mem.comment = "%s / channel %d" % (label, channel)
        data = self._mmap.get_packed()
        rec = data[offset:offset+RECORD_SIZE]
        freq_table = _frequency_table_number(rec[0x33], rx, mode)
        if freq_table:
            mem.comment += " | Table %s" % freq_table
        extra = RadioSettingGroup("extra", "Channel information")
        if freq_table:
            _readonly_text(extra, "frequency_table", "Frequency table", freq_table)
        if mode == 0x44:
            try:
                chirp_common.split_tone_decode(
                    mem, _tone(txtone), _tone(rxtone))
                if mem.tmode == "TSQL":
                    mem.rtone = mem.ctone
                elif mem.tmode == "DTCS":
                    mem.rx_dtcs = mem.dtcs
            except errors.RadioError:
                mem.comment += " | Analog tone encoding not understood"
            tone_table = _tone_table_number(data, rec[0x1D], rxtone, txtone)
            if tone_table is not None:
                mem.comment += " | QT/DQT %d" % tone_table
                _readonly_text(extra, "tone_table", "QT/DQT table", tone_table)
        else:
            common_id = rec[COMMON_ID_OFFSET]
            if 1 <= common_id <= 255:
                mem.comment += " | dPMR Common ID %d" % common_id
                _readonly_text(extra, "common_id", "Common ID", common_id)
            else:
                mem.comment += " | dPMR Common ID unknown"
                _readonly_text(extra, "common_id", "Common ID",
                               "Unrecognized value %d" % common_id)
            # Analogue QT/DQT data remains in digital records and is not
            # displayed as active signaling. Common ID is a separate byte.
        _channel_settings(extra, mem, data, zone, offset, mode, rec)
        mem.extra = extra
        mem.immutable = [
            "empty", "name", "freq", "offset", "duplex", "mode",
            "tmode", "rtone", "ctone", "dtcs", "rx_dtcs",
            "dtcs_polarity", "cross_mode", "tuning_step", "skip",
            "power", "comment",
        ]
        return mem

    def get_raw_memory(self, number):
        row = self._channels.get(self._flat_number(number))
        if row is None:
            return "Empty channel"
        start = row[-1]
        data = self._mmap.get_packed()[start:start+RECORD_SIZE]
        return "Channel record at 0x%05X: %s" % (start, data.hex(" "))
