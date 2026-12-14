# Koszul rank estimates by exterior degree

`Level P n` restricts the Koszul indices to exterior degree `n` and an arbitrary predicate `P`. When the predicate is preserved in both directions along every step, a match starting or ending in the allowed set stays in it. Starting at an outgoing index, insert the first available slot and increment its exponent. Starting at an incoming index, erase that slot and subtract one from its positive exponent.

`bounds_of_leading` applies the matching rank estimate twice to a map with the required leading entries. It yields `Bounds`, saying that the rank is at least the number of outgoing indices at the source and at least the number of incoming indices at the target. Each estimate uses only the entries that strictly increase polynomial degree.

Below the number of directions every index is outgoing or incoming. Thus `card_level_le` bounds the size of the level by the sum of the two neighboring rank bounds. At degree zero there are no incoming indices, so the estimate also applies at the start of a complex.
