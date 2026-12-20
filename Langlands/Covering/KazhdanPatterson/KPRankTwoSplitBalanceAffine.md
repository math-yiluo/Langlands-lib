# Affine cutoff formula for the split contribution

Fix a translation, compatible quotient and common split centralizer measures,
and compactly supported continuous tests forming a `kpJointSplitPair` with
`MatchesSplitScalar` at every infinite place. Write $L$ for the ordered
regular split pairs in the ordinary support and $P$ for `splitPeriodPairs`.
For a function $g$ on pairs, `splitExcess` forms

$$
E(g)=(n-1)\sum_{s\in L}g(s)+\sum_{s\in L,\ s^n\text{ has repeated entries}}g(s).
$$

For every sufficiently large finite set $S$ of finite places, choose orbital
evaluation data for each pair. `nonempty_splitPairOrbitData` gives such a
choice under the stated topological hypotheses, independently of the tests.
Write $I_0$ for the unweighted ordinary orbital integral and $I_1$ for the
sum of the ordinary weighted integrals over all infinite places and $S$.
Write $D$ for `splitLocalDifferences`, the sum of `splitOrbitProduct` over
$P$ and the same places. Each product uses a difference in just one block.

For the translated cutoff at $r$, let $O,C$ denote the ordinary and covering
periods, and $O_0,C_0$ the outside terms of `splitPeriod_balance`. For every
choice of the evaluation data and all sufficiently large $r$,
`splitPeriod_balance_affine` gives

$$
O-nC=O_0-nC_0+\frac{\operatorname{splitDegreeFactor}}{2n}
\bigl(2rE(I_0)-E(I_1)-D\bigr).
$$

## Derivation

For each pair in $P$, `mem_splitPeriodPairs` and `regular_splitPower_iff`
verify regularity of its power. `splitLocalDifferences_eventually` applies
`splitClassPeriod_difference` first with a common finite place threshold,
then with a common cutoff threshold by finiteness of $P$. Both steps keep
the freedom to choose orbital data after the places have been selected.
The ordinary sums obey `splitClassPeriod_affine` simultaneously for $L$.
Linearity of `splitExcess` combines the two ordinary sums. The result follows
by substitution into `splitPeriod_balance` using compactness of the translated
window. The dependence of the outside terms on the cutoff is retained.
