# Reduction of adjacent unitary holomorphy to adjoint and inverse identities

`AdjacentUnitaryHolomorphyReductionStatement` says that
`AdjointStatement` and `NormalizedAdjacentInverseStatement` imply
`AdjacentUnitaryHolomorphyStatement`. The conclusion is the adjacent case
of Mœglin–Waldspurger (1989), §I.1 (3), first assertion.

`adjacentUnitaryHolomorphy_of_adjoint_inverse` proves the reduction.
It chooses invariant positive forms from unitarizability and uses
`unnormalizedPresentationExistence_proof` and `inversionPairFactorsExistence`
for the original and the exchanged block data. In each direction there is one
inversion, and its certified L-polynomial is nonzero. The forward normalized
presentation has a regular point on the slice through the first exchanged
coordinate. For the reverse presentation the proof uses the explicit
normalization, checks its cleared equation, and finds a regular point on the
slice through the second coordinate. The swap carries the forward slice to
that reverse slice.

The two regular points give a dense common regular locus on the unit circle.
`adjacentSliceRestriction_hasBoundedSliceTestsOn` uses the adjoint and inverse
identities to bound all scalar tests of the forward cleared numerator there.
The forward normalization equation restricts to the slice because the
restricted denominator evaluates to the full denominator at the included
parameter.

`RationalFamily.exists_adjacentRegularPresentation_of_sliceBounds` cancels the
unit-circle zeros of the slice denominator and pulls the result back along
the difference of the exchanged coordinates. It supplies a full presentation
with the cleared normalization equation for the chosen forward unnormalized
family and pair factors. This presentation is regular at every parameter
where the two exchanged coordinates have equal real parts, the condition
in the holomorphy statement.
