# Normalized Haar measures in split similitude coordinates

`integralLinearHaar` and `integralScalarHaar` give mass one to the integral general
linear subgroup and the integral multiplier units of a compact open subring.
They use the compact-open Haar normalization in the Rankin–Selberg measure
library.

`SimilitudeModel.SplitCoefficients.normalizedHaar_eq_prod` identifies the volume-one
Haar measure on the similitude group with the pullback of the product of those two
measures. The split hyperspecial membership criterion in `SimilitudeSplitLevel`
identifies the image of the hyperspecial group with the product of the two
integral subgroups. The product measure gives that set mass one by the rectangle
formula, so uniqueness of normalized Haar gives the comparison. The integer
rings in the base and upper factors consist of elements whose nonnegative powers
lie in a compact subset of the coefficient algebra.

Over the upper coefficient algebra, `UnramifiedEtaleCoordinates.integralLinearHaar_eq_pi`
uses the entrywise equivalence with the product of general linear groups over the
component fields. Integrality of the entries of a matrix and its inverse is
componentwise, so Haar uniqueness again gives the equality with the pulled-back
product measure. Haar on each general linear group over a local field is right
invariant by `generalLinear_isMulRightInvariant`. The scalar factor is abelian.
Right invariance passes through finite products and transport, giving right
invariance of the normalized Haar measures on the two split similitude groups.
