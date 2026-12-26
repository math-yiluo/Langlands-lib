# Non-tempered rows through standard degree three

The source for the block decomposition, temperedness and the induction
is Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, §§1.5–1.6 and 1.10. The small
degree consequences below are derived from that decomposition and the
two commuting actions studied in `MixedDegree`.

For a presented non-tempered key of standard degree at most three,
`PacketTable.small_arthur_blocks` gives the following exhaustive possibilities.
Each ordered pair records the Langlands dimension and the Arthur dimension.

| Standard degree | Blocks with multiplicity |
| --- | --- |
| 2 | (1, 2) |
| 3 | (1, 3) or (1, 2) and (1, 1) |

Indeed, `Presents` supplies a block with Arthur dimension at least two.
Its Langlands dimension is one since a second factor of at least two
would give degree at least four. The remaining sum of positive dimensions
is at most one, hence it is empty or consists of a single line. Mapping the
multiset to whole dimensions therefore gives a multiset without repetitions.

`PacketTable.distinctGood_of_le_three` deduces injectivity of the good family.
A singleton has no paired remainder by the cardinality formula. In the
other case an entry in the remainder and its conjugate dual would have equal
dimension, contradicting the disjointness of the two parts after mapping to
dimensions. Here dimension preservation is assumed only for entries of
the remainder in degree three. `LocalSystem.DualDimensions` records the
uniform dimension identity across the coefficient fields. The abstract
catalogue has no such field by definition.

Consequently, in this range and under that dimension compatibility in degree
three, `LocalSystem.globalCase_iff_of_le_three` identifies the late global
case with non-temperedness. Degree at most one is tempered by
`Index.small_parameters`. In `LocalSystem.PadicRows.degreeRows` the proper
branch is thus empty, and the mixed branch is empty by
`LocalSystem.mixedInput_of_le_three`. The tempered rows supply the entire
`DegreeRows` input. This leaves the separate co-tempered calculations and
the global and spectral comparisons in the induction as explicit inputs.
