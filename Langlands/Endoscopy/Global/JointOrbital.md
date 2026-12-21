# Joint orbital integrals at infinity

The product construction for Arthur, *A stable trace formula I*, §4,
pp. 61–62, applies to the infinite places as a block. This module uses
[JointTests](JointTests.md) and the normalizations of
[LocalOrbital](LocalOrbital.md). The integration variable for a tuple
\(p=(p_w)_w\) of strongly regular points runs through
\[
  \prod_{w\mid\infty} G_{p_w}(F_w)\backslash G_w(F_w),
\]
where each group is the one in the indicated component. `point` evaluates
\((x_w^{-1}p_w x_w)_w\) by the local orbit maps on left cosets. The
measure is `Measure.pi` of the given quotient measures.
`InfiniteData.Integrals` makes sigma finiteness of the factors and
integrability of the restriction of every joint test explicit hypotheses.

`Integrals.classical` integrates the test evaluated at this tuple.
`Integrals.orbital` multiplies by
\(\prod_w |D^{G_w}(p_w)|_w^{1/2}\). On the stable side each factor
has one component and comes with rational representatives of the stable
class. `stableClassical` sums the classical integrals over the product of
these finite sets. `stable` uses the weight at the original tuple.
`Integrals.tests` and `stableTests` furnish the two families of linear
forms in the chosen measure coordinates.

On products of local tests the restriction is pointwise a product.
`Integrals.classical_pure` applies finite-product Fubini, and
`stableClassical_pure` expands the product of the local sums by
distributivity. Multiplication by the weights gives `Integrals.orbital_pure`
and `stable_pure`. The formulas apply on products while the integrals
themselves are defined on all joint tests.
