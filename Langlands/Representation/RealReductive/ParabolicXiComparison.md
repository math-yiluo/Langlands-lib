# Comparing the two Levi spherical functions

The lemma `Langlands.RealReductive.ParabolicPair.exists_weight_le_leviXi`
compares any Iwasawa coordinates $d_M$ on the zero Levi $M$ with any $d_L$ on
$L=MA$. For some $b,B\ge0$ and all $m\in{}^0L$ it gives

$$
 \Xi_{d_M}(m)(1+\sigma_M(m))^{-b}\le B\Xi_{d_L}(m).
$$

Here `leviZeroGroupEquiv` identifies ${}^0L$ with $M$. The polynomial factor
is useful because the exponent of the original nilradical integral in
`ConstantTermXiEstimate` can be increased. This comparison is derived from
weighted square integrability and `XiLocalization.spherical`.

Equip $M$ with two-sided Haar measure and transport it to ${}^0M$ and ${}^0L$
using `zeroLeviZeroGroupEquiv` and `leviZeroGroupEquiv` in reverse. Apply
`xiSquareWeightIntegrable` on both groups, choosing $b$ as the maximum of zero
and both thresholds. Pull the estimates back to $M$. By `length_zeroLevi` and
`length_levi`, both lengths agree with the ambient length, so `mixed` gives
finiteness of the integral of $\Xi_{d_M}\Xi_{d_L}(1+\sigma_M)^{-b}$.

Now apply `spherical` to the inclusion $M\to L$ and the weighted spherical
function on the left of the inequality. The maximal compact subgroup of $L$
lies in ${}^0L$, and its elements lift to the maximal compact subgroup of $M$
by the descriptions of both as intersections with the ambient maximal compact
subgroup. Right invariance follows from `weight_right`. Compact left
translation comparison follows from `weight_compare`. The resulting bound is
pointwise and uniform in $m$.
