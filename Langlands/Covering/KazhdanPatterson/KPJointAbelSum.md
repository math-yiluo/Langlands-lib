# The split orbital sum and its Jordan correction

For any continuous compactly supported ordinary test $u$ on the determinant
norm-one group, let $A u$ be its unweighted Abel transform for the chosen
additive and compact Haar measures. The definition `splitAbelTest` bundles
its continuity and compact support from `KPJointSplitAbel`.

The identity `splitPeriodization_abel` evaluates the rational periodization
of $A u$ at the identity coset. On a scalar diagonal $aI$, the integrand of
$A u$ agrees by definition with `ordinaryJordanAdeleTest` at $a$. On a
regular pair outside `splitPairsOver (ordinaryClasses F u)` the conjugacy
class misses the nonzero set of $u$. Thus `splitOrbitTest_abel` gives a zero
integrand. These two observations evaluate the two sums of
`splitPeriodization_one`.

By the change of variables `splitOrbitIntegral_eq_abel`, the sum of the
ordinary orbital integrals over those regular pairs is therefore
$$c\left(\mathcal P(Au)([1])-\sum_{a\in F^\times}
\int u(k^{-1}aI\,U(x)k)\,d(x,k)\right).$$
Here $\mathcal P$ denotes rational periodization, $U$ the upper shear, and
$c$ a positive real number determined by the measures and common to all
such $u$. This is `splitOrbitSum_eq_abel`. No scalar cancellation is assumed.
