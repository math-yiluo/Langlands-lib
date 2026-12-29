# A common convergence cone for derived inducing functionals

`DerivedJacquetCone c χ σ ω t` concerns the smooth Whittaker functionals
whose restrictions to smooth vectors lie in the complex span of
\[
v\longmapsto\omega(d\sigma(X_1)\cdots d\sigma(X_k)v)
\]
for words of arbitrary length in the real Lie algebra of the zero Levi.
The empty word includes the original functional. Individual words need
not satisfy the character law. For each smooth Whittaker functional in
this span the condition requires absolute convergence on every smooth
induced section throughout the same translated positive cone of level
\(t\). Only the restriction to smooth vectors enters the span condition.

`DerivedJacquetContinuation` states that under `GenericCell`, unitarity and
`SmoothWhittaker`, such a cone suffices for an `EntireJacquet` family.
This gives agreement with absolutely convergent integrals on some
translated positive cone and holomorphy on flat sections along every
complex affine line. The conclusion does not address nonvanishing.

This is an internal reduction for the continuation in Wallach,
*Real Reductive Groups II*, Theorem 15.4.1. Its formulation comes from
`JacquetMomentGeneration`. Differentiating a moment and transferring the
derivatives off the section on the open cell leads to words of zero Levi
derivatives acting on the inducing vector. For densities satisfying the
ordinary Whittaker equations one seeks to use the common cone to obtain
scalar continuation uniformly in the moment degree. The reduction
separates that argument from estimates establishing the common cone.
