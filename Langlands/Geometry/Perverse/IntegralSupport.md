# Integral pullback and the support condition

`Langlands.Geometry.Perverse.IntegralSupportStatement` concerns a
morphism $p:Y\to X$ of schemes and a bounded constructible complex $K$
over the condensed $\overline{\mathbb Q}_\ell$ coefficients of
[Basic](Basic.md). In each degree, vanishing of the geometric stalk at
$p(y)$ is equivalent to vanishing for $p^*K$ at $y$. This part works
for every morphism.

For an integral morphism the statement also gives
$$
\dim\overline{\{y\}}=\dim\overline{\{p(y)\}}.
$$
Consequently $p^*$ takes the upper middle bound $n$ to the same bound.
If $p$ is also surjective, the bound on $p^*K$ implies the bound on $K$.
One application is the projection from the geometric fibre over a finite
field, where the extension to an algebraic closure need not be finite.

This is a consequence of the pointwise support criterion in
[Basic](Basic.md), with the dimension convention of Beilinson, Bernstein
and Deligne, *Faisceaux pervers*, Astérisque 100 (1982), §2.2 and
(4.0.1). It combines detection at a single geometric point for
constructible modules (`mem_stalkZeroLocus_of_isZero_upperStar` in
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.StalkZeroLocus`) with
going up and incomparability for integral morphisms. The dimension
comparison uses Krull dimensions with the same extended values as the
definition of the upper bound.
