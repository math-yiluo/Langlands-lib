# Combining the split weights at the ordered roots

Let $F,U$ be the ordinary and covering tests of a `kpJointSplitPair`
with split scalar matching at every infinite place. Write $G_s(F)$ for
`weightedSplitOrbitIntegral` using the translated height and the orbital
measure of the common diagonal measures. The index $s$ is an ordered
pair of distinct nonzero rational entries.

`splitPowerTest` associates an ordinary compact test $B_s$ to $U$.
For distinct powered entries it uses `powerOrbitExtension` at the root
$\delta(s)$, the diagonal matrix with entries $s$. Otherwise $B_s=0$.
On the orbit, `splitPowerTest_mk` evaluates $B_s$ at the conjugate of
$\delta(s)$ by the projection of a covering element $g$. The result
is $U$ at the conjugate by $g$ of the rational lift of $\delta(s)^n$.
This formula uses the same conjugator in both evaluations. Surjectivity
of the projection proves `splitPowerTest_support`, since a nonzero
value places the power class in `coveringClasses`.

`splitPowerWeight_eq` expresses `splitExcess` for the sum of the
selected place weights, plus `splitLocalDifferences`, as

$$
 n\sum_s G_s(F) - \sum_s G_s(B_s).
$$

Both sums have finite support. The equality holds for every sufficiently
large finite selection of finite places and all corresponding orbit
evaluation data. The proof uses `weightedSplitOrbitIntegral_joint` to
write both global integrals on the selected places. At a regular power,
`orbitWeightDifference_eq_splitOrbitProduct` identifies their difference
place by place. A single threshold suffices on the finite set
`splitPeriodPairs`. The ordinary part of this difference restores one
copy on the pairs with distinct powers. The correction in `splitExcess`
provides that copy at the remaining pairs, in addition to the $n-1$
copies on all pairs. This proves the formula including the collisions.
