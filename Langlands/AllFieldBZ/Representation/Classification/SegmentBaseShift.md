# Precedence chains and positive base shifts

The base of a segment is its first cuspidal class. `Segment.PositiveBaseShift`
records that the second base is a positive integral determinant twist of the
first. These shifts compose by addition of their positive exponents.
`Segment.positiveBaseShift_of_transGen_precedes` applies this observation
along a nonempty chain of precedence edges. Integral twist freeness excludes
a return to the original base, giving `Segment.not_transGen_precedes_self`
and the two-edge consequence `Segment.Precedes.not_reverse`.

The argument uses the precedence convention of §4.1 of
[Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/).
