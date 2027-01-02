# Spherical insertion and weighted Abel transforms

`SplitAbelShifts` records the group identities needed to apply the local
coset calculation of `KPRankTwoSplitLetterCosets` to `splitAbelKernel`.
It consists of a homomorphism $j$ from a local rank-two group into the
adelic determinant norm-one group, diagonal shifts $d_S$, and shear offsets
$b_a(z)$. Conjugation by a member of the standard adelic compact must be
realized on $j$ by conjugation in the local compact. Each trace
representative $a$ with diagonal subset $S$ must satisfy
$$
 j(a)^{-1}z = z d_S U(b_a(z)),
$$
where $U$ is `normOneShear`. The inverse images under the action of the
two determinant representatives are required to act by $d_{\{0\}}d_{\{1\}}$
and its inverse, respectively. These properties are hypotheses of the
calculation.

Let $u$ be a compactly supported continuous test left invariant under
the image of the local compact. Let $v$ be such a continuous compact test
given by `insert`, the convolution of $u$ by the chosen letter.
`kernel_insert` uses compact conjugation invariance to bring the local
integral inside the compact conjugation in the Abel kernel. Left invariance
of $u$ makes the resulting function of the integration variable right
invariant under the local compact. `kernel_trace` and `kernel_det` then
apply the finite coset formulas and the group identities.

Write $A_w$ for `splitAbelTransform` with weight $w$. If
$w(z d_S,b_a(z)+x,k)=w(z,x,k)$ for the trace representatives and the
weighted kernels of $u$ at the shifted diagonals are integrable,
`transform_trace` gives
$$
 A_w v(z)=q A_w u(z d_{\{0\}})+A_w u(z d_{\{1\}}).
$$
Indeed translation in the additive Haar variable preserves the product
measure with the given $s$-finite compact-factor measure. This proves
integrability of every summand, allows the finite sum to pass through
the integral, and removes the offsets so the multiplicities apply.
For either determinant letter, `transform_det` gives the translated
transform of $u$ under the corresponding weight invariance by pointwise
equality of integrands.
