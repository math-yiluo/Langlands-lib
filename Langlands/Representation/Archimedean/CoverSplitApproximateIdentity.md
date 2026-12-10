# Approximate identity from the compact split kernel

For an ambient-regular minimal pair on a finite central cover, the compact
split kernel acts on continuous functions on the compact group. The
representation of the compact Levi is continuous, unitary, irreducible
and finite dimensional, and the Levi average uses probability Haar measure.
`coverSplitApproximateIdentity` divides the kernel by the scalar of its
limiting Schur average.

`exists_coverSplitApproximateIdentity_bounds` starts with a continuous
compact seed whose value at the identity is nonzero and a compact set of
induction parameters. It first chooses a determinant-localization power
\(J\) large enough for the uniform compact integral bound. The value
at the identity is unchanged. The kernel contraction estimate applied
to this prelocalized seed gives a second power \(N\) with positive mass
and a leading scalar bounded away from zero throughout the parameter set.
`exists_coverSplitApproximateIdentity_bounds_with_lower_bound` allows a
prescribed lower bound for the second power \(N\).

The kernel uses any smooth induced section with compact restriction given
by the total power \(J+N\). Its mass normalization uses \(N\), and its
leading scalar uses the prelocalized seed and \(N\). The uniform compact
integral bound applies at \(J+N\). The operator norm inequality then gives
a single supremum-norm bound, uniform in the parameter and nonnegative
split time \(s\). For each smooth right-covariant function \(u\),
the supremum norm of the error is bounded by
\[
 A e^{-s\delta}
 \left(\|u\|_\infty+D\sum_j\|D_{X_j}u\|_\infty\right),
 \qquad \delta>0.
\]
The error bound follows by multiplying the kernel contraction estimate
by the reciprocal scalar and using its uniform bound. The two
localizations combine the compact \(L^1\) and first derivative estimates
from the opposite-coordinate argument of Bernstein–Krötz, §12.1.4,
Theorems 12.2 and 12.3.
[*Smooth Fréchet globalizations of Harish-Chandra modules*](https://arxiv.org/abs/0812.1684)
