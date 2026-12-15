# Freeness at a sufficiently small tame level

`RegularTripleOrbitalData.diagonal` is the rational finite centralizer
mapped to the product of the away group and the extension group by the
specified two orbital identifications. `diagonal_one` shows that the
identity can be detected by projecting to any one away place. In fact,
`awayEquiv_spec` identifies this projection over an algebraic closure
with a conjugate of the usual centralizer inclusion. Both this inclusion
and extension of scalars are injective. The local component of the split
rational point is its ordinary diagonal image, which is injective by
`diagonalPoints_injective`.

`diagonal_free` applies this detection at the place supplied by
`TameLevelSufficientlySmall`. The diagonal is discrete by
`finiteOrbitDiagonal_discrete`. Its stabilizer of a pair of level cosets
is compact by `isCompact_compactOpenOrbitStabilizer`, hence finite. Each
conjugated stabilizer element therefore has finite order. The inverse
of its away component, viewed in the opposite group, belongs to the tame
level. Smallness makes its projection at the chosen place trivial. Undoing
inversion and conjugation gives the hypothesis of `diagonal_one`. This
argument needs no support restriction on the pair of conjugators.
