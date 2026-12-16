# Splitting a special unitary group of a Hermitian matrix

`Langlands.GroupScheme.HermitianMatrix.GroupModel` works with a separable quadratic
extension `L/k` of fields in a common universe `u` and a nonsingular Hermitian
form `H` for its field involution on a finite index type `I : Type` with decidable
equality. There is no restriction on the characteristic.

`scalarExtension` is the base change to `L` of the special unitary group scheme
from [HermitianMatrixGroupScheme](HermitianMatrixGroupScheme.md).
`splittingIso` identifies it with the special linear group on the same indices.
`isConnectedReductive` takes a pivot `p : I` and proves connected reductivity
of the original group over `k`.

This construction combines the matrix splitting of
[HermitianMatrixSplitting](HermitianMatrixSplitting.md) with the method of
[HermitianRootSplitting](HermitianRootSplitting.md) for a hyperbolic plane and
a diagonal middle block. On each test scheme over `L`, the coefficient algebra
splits into two copies of its global sections. Conjugation exchanges them by
`coefficientSplit_bar`. Their projections therefore meet the hypotheses of
`HermitianMatrix.splitEquiv` for the entire extended form. Composing this
multiplicative equivalence with the two point identifications gives `splitPoints`.
`splitPoints_apply` records projection on each matrix entry and
`splitPoints_naturality` uses the compatibility of first projection with
restriction of sections. `isoOfPointModels` yields the scheme isomorphism with
this exact effect on points (`splittingIso_hom_points`). Finally,
`SpecialLinear.isConnectedReductive`, transport by the isomorphism and
`IsConnectedReductive.of_fieldExtension` give the descent assertion.
