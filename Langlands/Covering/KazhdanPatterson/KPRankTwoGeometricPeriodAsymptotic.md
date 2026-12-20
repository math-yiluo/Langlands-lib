# Asymptotic comparison on the regular classes

`regularPeriodDifference` takes the ordinary diagonal period minus $n$ times the covering period and removes `ordinaryRemainderPeriod` minus $n$ times `coverRemainderPeriod`. The ordinary terms retained include every regular split class, even if its power is singular, and the roots of the regular elliptic powers. On the cover the retained terms are the regular split powers and the regular elliptic powers.

`eventually_mem_splitQuotientCutoff` shows that these translated height windows eventually contain each point. Lift the translated point through the canonical quotient homeomorphism and apply `eventually_mem_quotientCutoff` with a common cusp height. The chosen root evaluates to two on the coroot, so the required positivity holds.

`tendsto_regularPeriodDifference` applies to a `kpJointSplitPair` with `MatchesSplitScalar` at each infinite place and compatible period and Haar measures. Write $c$ for the split degree factor divided by $2n$. Let $E$ denote `splitExcess` over the ordered split pairs above the ordinary support, $I$ the unweighted ordinary orbital integral and $W_S$ the sum of the ordinary orbital integrals weighted at one place at a time over the infinite places and the finite set $S$. Write $D_S$ for `splitLocalDifferences` with the chosen orbit evaluation data. For all sufficiently large $S$ and every such choice, subtracting $2rcE(I)$ from `regularPeriodDifference` at height $r$ gives a limit of

$$-c\big(E(W_S)+D_S\big).$$

Indeed `splitPeriod_balance_affine` supplies the split polynomial for large heights. By `outsideSplit_balance`, after removing the remainders the remaining term is exactly `ellipticPeriodBalance`. Compactness and pointwise exhaustion give its convergence to zero by `tendsto_ellipticPeriodBalance`. This calculation leaves the two remainder sums separate.
