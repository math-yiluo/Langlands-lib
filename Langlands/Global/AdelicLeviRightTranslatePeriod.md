# The right-translate expansion of a Levi period

Let \(P\) be standard and \(k\) lie in the ambient Iwasawa compact subgroup.
The slice of a function \(\phi\) at \(k\) is \(m\mapsto\phi(mk)\) on
the Levi \(M_P(\mathbb A)\), with \(m\) read in the ambient group. For
\(s\in M_P(\mathbb A)^1\), put \(t=k^{-1}sk\). The right translate
\(\phi_t(y)=\phi(yt^{-1})\) restricts to the slice \(m\mapsto\phi(ms^{-1}k)\).

`LeviRightTranslatePeriodStatement` gives an expansion of the integral
over \(M_P(F)\backslash M_P(\mathbb A)^1\) of
\(\Lambda^{T_2,P}\phi_t(mk)\overline{\psi_t(mk)}\).
The first input function is measurable, bounded on compact sets and left
\(P(F)\)-invariant. The second is measurable and left \(P(F)\)-invariant.
For each \(R\subseteq P\), assume integrability of the kernel at each
fixed displacement on \((R\cap M_P)(F)\backslash M_P(\mathbb A)^1\)
with the quotient Haar measure. The expansion is the sum over those
quotients of the integrals of
\[
\Lambda^{T_1,R}\phi(mk)\,
\Gamma'^P_R\!\left(H_0(m)-T_1,\,
  T_2-T_1-\bigl(H_0(ms)-H_0(m)\bigr)\right)
\overline{\psi(mk)} .
\]

The proof uses right Haar invariance on the quotient to substitute \(ms\)
for \(m\). Since \((ms)k=(mk)t\), the two-height pointwise identity for
relative truncation applies at \(mk\). The compact factor on the right
preserves each height, so the two heights simplify to \(H_0(m)\) and
\(H_0(ms)\). The cutoff is jointly measurable in its point and translating
element by the finite sum of root and weight tests. On the lower rational
quotients the truncation and the cutoff are both left invariant.
`integrable_mul_rightTranslateGammaPrime_of_fixed` derives integrability
of each two-height kernel from the integrable fixed-displacement kernels.
The unfolding lemma transfers the integral of each coset sum to its lower
quotient and gives integrability on the upper quotient. Linearity then
integrates the finite parabolic sum.

The module also proves invariance of the cutoff under left multiplication
by the lower unipotent radical, since both heights are invariant under
that multiplication. `rightTranslateGammaPrime_intrinsicParabolic_mul`
factors the lower intrinsic parabolic into the ambient standard parabolic
and uses parabolic height covariance. Thus in relative Iwasawa coordinates
the displacement depends on the compact factor and the translating element.
The expansion is derived from Jacquet–Lapid–Rogawski
(26)–(27) on the Levi slices and uses the same translated cutoff as in
Zydor's equivariance argument. [H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, p. 194](https://www.math.columbia.edu/~hj/S0894-0347-99-00279-9.pdf#page=22),
[M. Zydor, *Periods of automorphic forms over reductive subgroups*, Theorem 4.1(4), p. 33](https://arxiv.org/pdf/1903.01697v2#page=33)
