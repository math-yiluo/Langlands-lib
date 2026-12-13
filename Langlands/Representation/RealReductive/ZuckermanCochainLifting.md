# Equivariant lifts of relative cohomology classes and coboundaries

The module supplies the lifting arguments for computing compact multiplicities
in `ZuckermanCohomology`. They are consequences of compact semisimplicity, and
apply to the relative Lie algebra complex for any finite-dimensional complex
Lie algebra $L$ with a commuting compact group action on the coefficients.
Specifically, the compact action is the group part of a pair module.

For an equivariant map $p:M\to N$ with semisimple source,
`lift_of_semisimple` lifts an equivariant linear map $f:E\to N$ with values in
$\operatorname{im}p$ to an equivariant linear map $E\to M$. Choose an invariant
complement of $\ker p$ and take the unique lift of each $f(e)$ in this
complement. Uniqueness proves both linearity and equivariance.

`cochainAction` acts by postcomposition on a stable subspace of alternating
maps. Evaluating at tuples of basis elements embeds this space equivariantly
in a finite product of the coefficient module. Finite orbit spans pull back
along this injection. Composing a functional with a linear left inverse of
the injection gives continuity of its orbit coefficients. Compactness now
implies semisimplicity by `HasContinuousFiniteOrbits.isSemisimple`.

Apply the lifting result to the projection of relative cocycles onto relative
cohomology to obtain `lift_classes`. For positive-degree coboundaries, apply
it to the Chevalley–Eilenberg differential on relative cochains, with target
the space of functions of the cochain arguments. The differential commutes
with the group action by `differential_postcompose`. This gives
`lift_boundaries`, an equivariant linear choice of primitives for an
equivariant linear family of coboundaries.
