# Inverse densities in Shahidi's measure equations

For an additive measure on the field, `unitsMeasureFromField` pulls the
measure back along the inclusion of the units and uses density \(|z|^{-1}\).
Left multiplication by \(z\) scales the pulled-back additive measure by
\(|z|^{-1}\), which cancels the change of density. Compact finiteness follows
from continuity of the density on the units. Open sets of positive additive
mass retain positive mass with the density. This yields a multiplicative Haar
measure. Applying the forward density \(|z|\) recovers the additive measure
when the origin is null, as required in item 2 of Shahidi (1984), p. 76.

`matrixMeasureFromGeneralLinear_weightedRestriction` proves the analogous
cancellation for item 5, p. 77. The forward determinant density cancels
`weightedRestriction` on the invertible locus. The measurable embedding
then pushes the pullback of the matrix measure to its restriction to that locus.

F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures
for GL(n)*, Amer. J. Math. 106 (1984), 67–111.
