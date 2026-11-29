# The middle Tits obstruction in a unitary chart

`OuterTypeAUnitaryAlgebra.MiddleUnitaryChart` stores a finite Galois
splitting field, a quadratic center, and a twisted unitary matrix
cocycle. Its special unitary group is isomorphic to the supplied group,
and its chart discriminant represents the supplied Brauer class.

`OuterTypeAUnitaryAlgebra.exists_middleUnitaryChart` constructs this chart
for an affine, locally finite-type, simply connected group with an actual
Tits index numbered by the Cartan matrix of type `A_(2m+1)` and with
nontrivial star action. The supplied star-fixed character must equal the
fundamental character with number `m` in the numbering that starts at
zero. The represented class is its Tits obstruction. The finite
coordinate presentation gives the discrepancy
matrices, and the quadratic star field inside the coefficient field
distinguishes the inner and outer formulas. The resulting cocycle gives
the group isomorphism by unitary descent. For the class comparison,
`NumberedExteriorWeightBaseChange` gives multiplicity one and maximality
at the absolute middle fundamental weight in the degree `m + 1`
representation. `MiddleExteriorAbsolute` identifies its Tits class with
the discriminant computed from this same cocycle.

This is the type `A` middle-weight construction in Knus–Merkurjev–Rost–Tignol,
*The Book of Involutions*, §27.B, printed p. 378 (PDF p. 401), using the
unitary description in (26.9), printed p. 366 (PDF p. 389), and the
middle exterior discriminant algebra in (10.28), printed p. 128
(PDF p. 151).
