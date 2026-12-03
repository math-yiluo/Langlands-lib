# First jets of similitude coordinates

`SimilitudeCoordinateJet` says that evaluating each coordinate at a
similitude over the dual numbers records its value and real derivative
along the given complex-valued curve. `SimilitudeCoordinateJet.regularFunction`
extends the identity to each function in the similitude coordinate ring.
Choose a representative in the polynomial presentation. The constant,
sum, and multiplication-by-a-variable steps follow from the corresponding
rules for dual numbers and real derivatives.

This is the polynomial-presentation form of the regular-function jet
construction in `AffinePointCoordinateJet`. The presentation is the one
in `SimilitudeCoordinates` used for universal coefficient specialization
by `AlgebraicOrbitContinuityProof`.
