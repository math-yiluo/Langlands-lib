# Affine charts of the relative Lie scheme

`Langlands.GroupScheme.Lie.relativeVectorAffine` proves
`RelativeVectorAffineStatement` in every universe. For any commutative ring
$R$ and any group scheme $G$ affine over $\operatorname{Spec}R$, the symmetric
algebra model represents the relative Lie functor. Each relative model has
a unique comparison from this model with the specified affine point formula.
The comparison intertwines the adjoint actions on every test scheme over the
base. The proof uses no smoothness or finiteness assumptions.

## Comparing the thickenings

Write $k$ for the integers lifted to the universe of the test rings. For
any commutative ring $A$, `DualNumberBaseChange.affineIso` identifies
$\operatorname{Spec}A[\varepsilon]$ with the pullback of
$\operatorname{Spec}A$ and $\operatorname{Spec}k[\varepsilon]$ over
$\operatorname{Spec}k$. This last base is terminal, so the pullback is a
product. The two projection formulas for the inverse of `affineIso` give
exactly the components of `affineThickeningMap A`. This proves
`affineThickeningMap_isIso`.

For an $R$-algebra $A$, the first projection identifies the constant
inclusion $A\to A[\varepsilon]$ and shows that the comparison is over
$\operatorname{Spec}R$. Restriction along the zero section corresponds to
reduction modulo $\varepsilon$, as one checks on both projections. The
comparison commutes with every $R$-algebra map $A\to B$ because the induced
map of dual numbers applies the given ring map to both coefficients and
preserves the image of the integral dual numbers.

## From affine points to all schemes

Precomposition with the thickening isomorphism gives `onKernel`, a bijection
from `relativeKernel G` on the affine test to `Additive (lieKernel G A)`.
The zero section calculation ensures that it restricts to the indicated
kernels. Naturality gives compatibility with `lieKernelMap`. Composing with
`vectorPoints G A` and using `vectorPoints_naturality` yields an isomorphism
from the kernel presheaf to the presheaf of points of `vectorScheme G` after
restriction to affine tests.

The functor `algSpec R` is fully faithful and its image covers each scheme
over the base in the Zariski topology. Indeed, every member of the usual
affine cover with its induced structure map belongs to the essential image
by `essImage_algSpec`. Both presheaves are sheaves, by `relativeKernelSheaf`
and subcanonicity. Mathlib's `Functor.IsCoverDense.Types.presheafIso` extends
the affine isomorphism to all tests. Its restriction formula at the identity
of an affine test recovers the original bijection. Applying
`RelativeVector.ofYonedaIso` to the inverse supplies the relative model
with the conjugation action, using affineness of `vectorScheme G`.

## Uniqueness and equivariance

For any `RelativeVector G` denoted by $V$, compose `V.yonedaIso` with the
extended isomorphism and use full faithfulness of `schemeYoneda`. The
resulting map from $V.X$ to `vectorScheme G` is the inverse of the desired
chart $e$. On an affine point $x$ of $V.X$ it sends $x$ to
`vectorPoints G A` applied to `onKernel G A (V.points _ x)`. Injectivity of
`vectorPoints` then gives `IsRelativeVectorChart V e`. For another chart,
postcompose with $e^{-1}$ and use surjectivity of `vectorPoints` to obtain
identity on every affine point. Taking the identity point over
`functionAlgebra G` proves equality of the charts.

On affine tests, precomposition preserves multiplication and inverses, and
the projection formula identifies the acting point on the thickening with
its constant lift. Thus `V.adjoint_spec` becomes precisely the conjugation
formula for `G.adjoint`. For any action satisfying `RepresentsAdjoint`,
postcomposition with $e^{-1}$ now identifies the two sides of equivariance
on affine tests. Naturality of the two actions and separatedness of the
sheaf of points of $V.X$ give equality on every test scheme.

This is an internal derivation of the comparison formulated in
`Langlands.GroupScheme.Lie.RelativeVectorAffine` from the two descriptions
of the identity kernel and the symmetric algebra point equivalence.
