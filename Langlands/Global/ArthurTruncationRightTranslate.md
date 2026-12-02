# The right-translate expansion for relative truncation

Let \(P\) be standard and let \(\phi\) be a measurable function bounded on
compact sets and left invariant under \(P(F)\). For an adelic element \(s\),
write \(\phi_s(y)=\phi(ys^{-1})\). `relativeTruncationRightTranslate` expands
\(\Lambda^{T_2,P}\phi_s(xs)\) as the sum over \(R\subseteq P\) and
\(\delta\in R(F)\backslash P(F)\) of
\[
\Lambda^{T_1,R}\phi(\delta x)\,
\Gamma'^P_R\!\left(H_0(\delta x)-T_1,\,
  T_2-T_1-\bigl(H_0(\delta xs)-H_0(\delta x)\bigr)\right).
\]
Each coset sum has finite support at the given \(x,s,T_1,T_2\). This is
the relative form of the right-translate identity in Jacquet–Lapid–Rogawski
(26), used by Zydor to compare the constant coefficients of translated
periods. [H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, p. 194](https://www.math.columbia.edu/~hj/S0894-0347-99-00279-9.pdf#page=22),
[M. Zydor, *Periods of automorphic forms over reductive subgroups*, Theorem 4.1(4)](https://arxiv.org/pdf/1903.01697v2#page=33)

`rightTranslateGammaPrime_eq_sum` writes the coefficient as a sum over
\(R\subseteq S\subseteq P\). Its two factors are \(\tau_R^S\) at the original
height shifted by \(T_1\) and \(\widehat\tau_S^P\) at the translated height
shifted by \(T_2\). Both factors are invariant under \(R(F)\) in the point
variable. To get finite support, the proof uses the hatted cutoff to bound
the outer cosets in \(S(F)\backslash P(F)\) and the unhatted cutoff to bound
the inner cosets in \(R(F)\backslash S(F)\).

Constant terms commute with right translation, so the translate in the
constant-term value at \(\delta xs\) cancels \(s\) and leaves the value at
\(\delta x\). The proof applies `truncationCancellation` to this constant
term along \(S\) using \(T_1\), then applies `tsum_nestedCosets` to multiply
the two rational coset representatives. Swapping the finite parabolic
sums and collecting the two cutoffs gives the stated \(\Gamma'\) factors.

`rightTranslateGammaPrime_map_mul` simplifies the displacement when
\(y=pk\) with \(p\in R(\mathbb A)\). The difference
\(H_0(ys)-H_0(y)\) agrees with \(H_0(ks)-H_0(k)\) after passing to
\(\mathfrak a_R\), because the two parabolic heights gain the same left
logarithm. Their difference in \(\mathfrak a_0\) lies in the span of the
coroots of \(R\). The hatted cutoffs in the coefficient use weights
vanishing on that span. In Iwasawa coordinates \(k\) lies in the compact
subgroup and \(H_0(k)=0\), so the displacement there depends only on
\(k\) and \(s\).
