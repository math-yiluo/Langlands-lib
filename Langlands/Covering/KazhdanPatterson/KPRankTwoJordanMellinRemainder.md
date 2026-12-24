# Local nonpowers in the Jordan period

Fix a number field containing a primitive $n$th root of unity and an infinite place $w$. `jordanNonpowerIndices` selects, among the good Jordan indices in the covering support, the scalars that fail to be $n$th powers in the completion at $w$.

`jordan_nonpower_real` proves that each such failure requires $n=2$, a real place, and a negative scalar under the real completion isomorphism. Indeed, complex elements have $n$th roots by algebraic closedness. A real place forces $n=1$ or $n=2$ by `eq_one_or_eq_two_of_isReal`. The first degree gives no exceptions and a nonnegative real number has a square root. In each case a root of a unit transports back to a unit in the completion. Thus both the original `jordanLocalRemainder` and the new `jordanMellinRemainder` vanish identically if $n\ne 2$ or $w$ is not real.

For a covering test $U$ and scalar $a$, `jordanCompactTest` averages `coverJordanAdeleTest` over the compact factor. `jordanMellinRemainder` sums the truncated Mellin integrals of those averages against `jordanIdeleTwist` over the exceptional indices. The measure on idèles includes the absolute value weight, and the lower bound on the logarithm is $-2r$.

`tendsto_jordanLocalRemainder_sub_mellin` proves that replacing the original remainder for any continuous height shift by this sum gives an error tending to zero. A local nonpower is a global nonpower, hence the twist is nontrivial on norm-one idèles. The compactly supported continuous orbit tests therefore satisfy `tendsto_jordanTwistedIntegral_sub_mellin`, and there are only finitely many indices.

`exists_jordanPeriodMellinLimits` applies this internal reduction to `exists_jordanPeriodLimits`. With its same cancellation hypotheses, the ordinary Jordan period tends to the sum of primitive masses times a common scalar. After subtraction of a fixed multiple of the Mellin remainder the covering period tends to the sum over global powers with the same normalization, for anti-genuine tests. Convergence of the exceptional Mellin sum is left open by this identity.
