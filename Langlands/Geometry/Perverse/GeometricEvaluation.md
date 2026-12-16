# Geometric evaluation and support of constructible internal modules

Let $X$ be a scheme, $x\in X$ a point and $\ell$ a prime. Use `Modules ℓ X` and `coeff ℓ X` from [the middle bounds](Basic.md). Put $K=\overline{\kappa(x)}$. The functor `ProEtale.CondensedQbarGeometricEvaluation.fiber ℓ X x` first pulls a module back to $\operatorname{Spec}K$, then evaluates at the terminal pro-étale object and reads the resulting module over $\overline{\mathbf Q}_\ell$.

`GeometricEvaluationStatement` asks for preservation of finite limits and short exact sequences on the entire category of these internal modules. For a **constructible** internal module $M$ it also asserts the equivalence

$$
 \mathrm{fiber}_x(M)=0\quad\Longleftrightarrow\quad
 x\in\texttt{stalkZeroLocus}\ (\ell,M).
$$

The condition on the right means that for every separably closed field in the scheme universe and every point over $x$ with that field, the pullback of $M$ is a zero internal module. The condition on the left concerns an ordinary vector space at a single choice of algebraic closure. This comparison applies to each ordinary cohomology module used in the support condition. Detecting that the original module vanishes on the entire scheme is a further assertion.

This is an internal comparison of two constructions in `weil-conjectures` at `a25955cde4f85f67bef3149a6efc3efe20c22132`. The functor is defined in `AlgebraicGeometry.CondensedQbarCoefficientConstruction` and the locus in `SixFunctors.ProEtale.ModuleObject.StalkZeroLocus`. The constructibility restriction on the equivalence comes from the finite presentation of the geometric pullback in `SixFunctors.ProEtale.ModuleObject.FinitelyPresentedStalk`.
