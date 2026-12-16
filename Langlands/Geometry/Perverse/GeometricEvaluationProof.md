# Exact geometric evaluation and detection of vanishing

`geometricEvaluation` proves [the geometric evaluation statement](GeometricEvaluation.md)
for every prime $\ell$, scheme $X$ and point $x\in X$. The comparison is internal
to the condensed coefficient model in `weil-conjectures` at
`a25955cde4f85f67bef3149a6efc3efe20c22132`.

## Exactness

For an algebraically closed field $K$, `fieldFiber K ℓ` evaluates an internal
module at the terminal pro-étale object of $\operatorname{Spec} K$. It transports
the action along the coefficient isomorphism, passes from internal modules in
abelian groups to ordinary modules and restricts scalars along the universe
lift of $\overline{\mathbf Q}_\ell$. Each of these functors preserves finite
limits. In particular, `DerivedExtendScalars` provides the finite-limit
instance for `Mod.comap`.

The functor `fiber ℓ X x` first pulls back along `geometricPoint X x`, then
applies `fieldFiber`. Pullback also preserves finite limits, so Lean infers
`fieldFiberPreservesFiniteLimits` and `fiberPreservesFiniteLimits` by unfolding
the two composites in turn. The instances `fiber_additive` and `fiber_colimits`
give preservation of zero morphisms and finite colimits. Thus
`ShortComplex.ShortExact.map_of_exact` applies to every short exact sequence
in `Modules ℓ X`.

## Detection at a point

Let $K$ be algebraically closed, $s\colon\operatorname{Spec} K\to X$ have image $x$, and $M$ be constructible. The pullback $N=s^*M$ is finitely presented by `isFinitelyPresented_upperStar_of_isConstructibleModuleObject`. Write $N$ as the cokernel of a matrix between finite powers of the regular module.

* Every nonzero endomorphism of that regular module is an isomorphism by `isIso_of_ne_zero_of_subsingleton`. The spectrum is quasi-compact, quasi-separated and has a single point. The pivot argument `exists_le_iso_cokernel_biproduct_fin` therefore identifies $N$ with a finite free module of some rank $d$.
* For $d>0$ the first inclusion and projection exhibit the regular module as a retract. Evaluation preserves this retraction. If the evaluation of $N$ were zero, so would be the evaluation of the regular module. But `fieldRegularCoordinates` identifies the latter with $\overline{\mathbf Q}_\ell$, which is nontrivial. Thus vanishing forces $d=0$, and the empty biproduct is zero.
* Now `mem_stalkZeroLocus_of_isZero_upperStar` propagates vanishing of $s^*M$ to every point over $x$ with values in a separably closed field in the universe of $X$. Conversely, membership in that locus gives vanishing for $s$ itself, and evaluation sends zero to zero.

The final step uses `evaluateAt` with $K=\overline{\kappa(x)}$ and the map `geometricPoint X x`. Its image is $x$ because it factors through the canonical map from $\operatorname{Spec}\kappa(x)$. This proves the asserted comparison with `stalkZeroLocus` for each individual point.
