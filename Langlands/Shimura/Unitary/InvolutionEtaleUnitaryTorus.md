# Splitting the unitary group of a finite étale algebra

Let $B$ be a commutative finite étale algebra over a field $k$ of
characteristic zero, with involution $τ$ and a unit $a$ satisfying
$τ(a)=-a$. For a basis of $B$ indexed by `Fin d`,
`SchemeModel.etaleUnitarySplitTorusIso` identifies the unitary group
scheme over the algebraic closure of $k$ with a split torus. Its
coordinates are indexed by representatives of the exchanged pairs of
geometric factors of $B$.

This is the multiplier-one restriction of the construction in
`InvolutionEtaleTorus`. On each test algebra over the algebraic closure,
`etaleSimilitudeSplitPointsEquiv` uses the coordinate `none` for the
multiplier and `some i` for each pair. Restrict to the kernel and drop
`none`. The inverse inserts the unit there. Composing with
`unitaryEquivKernel` gives `etaleUnitarySplitPointsEquiv`. Naturality
follows by evaluating the similitude naturality identity at `some i`.

For the scheme comparison, identify affine points after base change
with the unitary elements using `unitaryAffinePointsEquiv`. The resulting
natural coordinates agree with the units of the product algebra through
`WeilGm.piTensorEquiv`. The affine point isomorphism criterion followed
by `WeilGm.splitIso` gives the asserted isomorphism of group schemes.
