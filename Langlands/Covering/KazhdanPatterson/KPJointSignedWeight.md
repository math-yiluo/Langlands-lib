# Weighted Abel integrals for the semisimple coefficients

Use a signed word pair with tests $F,U$ and a translated split cutoff.
Write $w$ for its `splitOrbitWeight` and $A_t$ for `splitAbelOrbit` at
a regular ordered diagonal $t$. Define `ordinaryAbelWeight` by integrating
$w(A_t(x))$ against the ordinary triangular kernel of $F$ at $t$ over
the additive and compact variables $x$. Define `coverAbelWeight` by
integrating $w(A_{t^n}(x))$ against the covering kernel of $U$ at the
root $t$ when $t^n$ is regular. The covering summand is zero for a
scalar power.

`abelWeightDifference` is $n$ times the sum of the ordinary integrals
minus the sum of the covering integrals. These sums over ordered regular
roots reduce to finite sums in `abelWeightDifference_eq_sum`. The
ordinary and covering orbital tests vanish outside the respective
finite sets of roots, and their evaluations in Abel coordinates give
the two kernels.

Assume compatibility of the ordinary period measure, split scalar and
central matching at infinity, and cancellation of the signed local mass
at the selected infinite place. `semisimpleConstant_weight` selects a
common sufficiently large finite set for `semisimpleConstant_eq` and
`splitPowerWeight_eq`, with an orbit evaluation at each root. The two
identities remove the auxiliary local evaluations. The remaining
elliptic sum reduces by `elliptic_sum_eq` to trace-zero classes with
locally nonsquare parameters.

Let $d$ be the split degree factor and let $c>0$ be the common
measure factor of `splitOrbital_eq_both_abel`. For every word and
associated pair, `semisimple_abel` gives the slope
$\frac{d}{2n}2(n-1)cP$, with $P$ the ordinary `abelPeriod`, and the
semisimple constant
$$
-\frac{d}{2n}c\,\mathrm{abelWeightDifference}
+\sum_{a\in\mathrm{locallyEllipticParameters}}\mathrm{ordinaryRegularTerm}(\mathrm{traceZeroClass}(a)).
$$
The unweighted change of variables gives the slope after scalar
Jordan cancellation. The weighted change uses continuity of $w$.
For a collision the extended power test vanishes on the orbit, in
agreement with the convention for `coverAbelWeight`.
