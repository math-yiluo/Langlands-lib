# Tested decay of a finite regularized spectral pairing

Delorme's Lemma 7.6 (P. Delorme, *On the spectral theorem of Langlands*, Advances in
Mathematics **426** (2023), 109107, journal p. 32) says that the regularized pairing
\(\omega^T_{P_0}(E(\lambda),\Phi)^Z\) of Theorem 7.1 (journal pp. 25–26), tested against a smooth
compactly supported function \(a\) on \(i\mathfrak a_P^*\) with support in the generic set
\(H_c\), satisfies
\[
\lim_{T\to\infty}\int_{i\mathfrak a_P^*}a(\lambda)\,\omega^T_{P_0}(E(\lambda),\Phi)^Z\,d\lambda=0 ,
\]
where, as defined on journal p. 31, the limit is taken as \(\lVert T\rVert\to\infty\) with \(T\)
in the fixed sector \(d_{P_0}(T)\ge\delta\lVert T\rVert\) (for a fixed \(\delta>0\)).
Delorme's proof is one sentence: it follows from the definition of \(\omega^T_{P_0}\), from (7.12)
(journal p. 25) and from the rapid decrease of the Fourier transform of a smooth compactly
supported function on \(\mathbb R^n\). This module states and proves that Fourier step for the
finite sums `affineRegularizedSum` of the module
`Langlands.Global.AdelicAffineRegularizedSpectralPairing`, which have the shape of
\(\omega^T_{P_0}\) after (7.9)–(7.12). The statement is abstract: the at least linear growth of
every Fourier phase in the scale (hypothesis 7 below) is an input, not derived here from the
sector condition, the projected truncation vectors or the actual weak pairing.

## The finite regularized sum

For a finite index type `I`, finite coordinate types `σ i`, affine evaluations
\(a_{i\alpha}:\mathbb C^n\to\mathbb C\), coefficients \(c_i:\mathbb C^n\to\mathbb C\), real weights
\(t_{i\alpha}\) and polynomials \(p_i\in\mathbb C[X_\alpha:\alpha\in\sigma_i]\),
`affineRegularizedSum a c t p s` is
\[
\sum_i c_i(s)\,\exp\Bigl(\sum_\alpha t_{i\alpha}\,a_{i\alpha}(s)\Bigr)\,
  R\bigl(a_i(s),\,p_i(X+t_i)\bigr),
\]
where `polynomialShift t P` is the translate \(P(X+t)\) and
`negativeOrthantRegularizedIntegral z P` is
\[
R(z,P)=\sum_k P_k\prod_\alpha \frac{(-1)^{k_\alpha}k_\alpha!}{z_\alpha^{k_\alpha+1}}
\]
(`orthantFactor k z` is \((-1)^k k!/z^{k+1}\)); for \(\operatorname{Re}z_\alpha>0\) it is the
integral of \(e^{\langle z,X\rangle}P(X)\) over the negative orthant
(`negativeOrthantRegularizedIntegral_eq_integral`). In Delorme's (7.12) the summand of a parabolic
\(Q\) and an exponent \(\mu\) is \(C_Q\,[p_Q(\varphi,\Psi_{0,\mu})_Z(\partial)\,
e^{\langle\cdot,T_Q\rangle}\theta_Q^{-1}](\lambda-\mu)\); matched with `affineRegularizedSum`, the
weights \(t_{i\alpha}\) play the role of coordinates of the cutoff \(T_Q\) and the affine
evaluations that of coroot evaluations of \(\lambda-\mu\).

## Binomial expansion

`negativeOrthantRegularizedIntegral_polynomialShift` expands the regularized integral of a
translate by the binomial theorem in every coordinate:
\[
R\bigl(z,P(X+t)\bigr)=\sum_{d\in\operatorname{supp}P}\ \sum_{j\le d}
  \Bigl(P_d\prod_\alpha t_\alpha^{\,d_\alpha-j_\alpha}\binom{d_\alpha}{j_\alpha}\Bigr)
  \prod_\alpha\frac{(-1)^{j_\alpha}j_\alpha!}{z_\alpha^{j_\alpha+1}},
\]
where \(j\le d\) runs over the functions \(j:\sigma\to\mathbb N\) with \(j_\alpha\le d_\alpha\) for
every \(\alpha\) (`Fintype.piFinset`). The real numbers \(t_\alpha\) are cast to \(\mathbb C\). This
is the Leibniz expansion of \(p_Z(\partial)\) applied to \(e^{\langle\cdot,T_Q\rangle}\theta_Q^{-1}\):
a polynomial in the truncation coordinates times derivatives of the reciprocal of the product of
the coroot evaluations.

## The statement

`AffineRegularizedTestedDecayStatement` quantifies over a natural number \(n\), a finite index
type `I`, finite types `σ i`, a type `A` and the following data:

- complex-linear forms `lin i α` on \(\mathbb C^n\) and complex constants `b i α`; the affine
  evaluations are \(a_{i\alpha}(s)=\mathrm{lin}_{i\alpha}(s)+b_{i\alpha}\);
- coefficients `c i` \(:\mathbb C^n\to\mathbb C\), polynomials `p i` (independent of the weights),
  and a set \(W\subseteq\mathbb C^n\);
- a filter `l` on `A`, a scale \(r:A\to\mathbb R\), weights \(t:A\to\prod_i(\sigma_i\to\mathbb R)\),
  and a test function \(\beta:\mathbb R^n\to\mathbb R\).

Its hypotheses are:

1. \(W\) is open;
2. every \(c_i\) is complex differentiable on \(W\);
3. every \(\mathrm{lin}_{i\alpha}\) is real on real vectors: the imaginary part of
   \(\mathrm{lin}_{i\alpha}(x)\) is \(0\) for \(x\in\mathbb R^n\subseteq\mathbb C^n\);
4. every \(b_{i\alpha}\) is purely imaginary;
5. \(r(T)\to+\infty\) along `l`;
6. there is a real \(B\) with \(\lvert t_{i\alpha}(T)\rvert\le B\,r(T)\) for all \(i,\alpha\),
   eventually along `l`;
7. there is \(\kappa>0\) such that, eventually along `l`, for every \(i\) some
   \(x\in\mathbb R^n\) of sup norm at most \(1\) satisfies
   \(\kappa\,r(T)\le\bigl\lvert\sum_\alpha t_{i\alpha}(T)\operatorname{Re}\mathrm{lin}_{i\alpha}(x)
   \bigr\rvert\);
8. \(\beta\) is smooth (`ContDiff ℝ ∞`) and has compact support;
9. for every \(x\) in the topological support of \(\beta\), the point
   `imaginarySlice x` \(=(ix_1,\dots,ix_n)\) lies in \(W\) and
   \(a_{i\alpha}(ix)\ne0\) for all \(i,\alpha\).

The conclusion is that
\[
\int_{\mathbb R^n}\beta(x)\,\mathrm{affineRegularizedSum}\ a\ c\ (t(T))\ p\ (ix)\,dx\longrightarrow0
\]
along `l`, the integral being for Lebesgue measure on \(\mathbb R^n\) (`Fin n → ℝ` with its
product measure).

Hypothesis 9 keeps the support of the test inside the common domain \(W\) of holomorphy of the
coefficients and away from the zeros of all the displayed affine denominators \(a_{i\alpha}\). It
is not the same as Delorme's condition that the support lies in \(H_c\): Delorme defines \(H_c\)
(journal p. 25, Theorem 7.1(i)) by analyticity of the summands, and a summand can be analytic at a
zero of a displayed denominator after cancellation (for one coordinate, \(a(s)=s\), \(c(s)=s\)
and \(p=1\) give the summand \(e^{ts}\), analytic at \(s=0\)). When the summands are written as
in (7.12), hypothesis 9 therefore describes a sufficient subregion of \(H_c\).

Hypothesis 7 says that the phase vector of every summand grows at least linearly in the scale.
When `l` is not the bottom filter, eventually \(r(T)>0\) and hypothesis 7 holds at some \(T\);
since the sum over an empty `σ i` is \(0\), this forces every `σ i` to be nonempty, so a summand
whose phase does not depend on \(T\) is not covered. When `l` is the bottom filter, hypotheses 5–7
hold vacuously and the conclusion is automatic; the Lean statement keeps arbitrary filters. In
Delorme's application the weights are the coordinates of \(T\), the scale is \(\lVert T\rVert\)
and \(T\) tends to infinity in the sector \(d_{P_0}(T)\ge\delta\lVert T\rVert\).

## The proof

`affineRegularizedTestedDecay` proves the statement. The route is Delorme's.

1. **Expansion.** `negativeOrthantRegularizedIntegral_polynomialShift` (proved from the linearity of
   `negativeOrthantRegularizedIntegral` in the polynomial and the binomial theorem for
   `polynomialShift`) writes `affineRegularizedSum` as a finite sum over \(i\), \(d\in\operatorname
   {supp}p_i\) and \(j\le d\) of
   \[
   \Bigl(p_{i,d}\prod_\alpha t_{i\alpha}^{\,d_\alpha-j_\alpha}\binom{d_\alpha}{j_\alpha}\Bigr)\,
   c_i(s)\,\exp\Bigl(\sum_\alpha t_{i\alpha}a_{i\alpha}(s)\Bigr)
   \prod_\alpha\frac{(-1)^{j_\alpha}j_\alpha!}{a_{i\alpha}(s)^{j_\alpha+1}} .
   \]
2. **Fourier phase.** By hypothesis 3, \(\mathrm{lin}_{i\alpha}(ix)=i\sum_j x_j R_{i\alpha j}\) with
   \(R_{i\alpha j}=\operatorname{Re}\mathrm{lin}_{i\alpha}(e_j)\). Hence on the imaginary slice
   \[
   \exp\Bigl(\sum_\alpha t_{i\alpha}a_{i\alpha}(ix)\Bigr)
   =e^{2\pi i\langle x,\xi_i(T)\rangle}\exp\Bigl(\sum_\alpha t_{i\alpha}b_{i\alpha}\Bigr),
   \qquad \xi_i(T)_j=\frac1{2\pi}\sum_\alpha t_{i\alpha}(T)R_{i\alpha j},
   \]
   and by hypothesis 4 the second factor has absolute value \(1\).
3. **Euclidean coordinates.** The integral over `Fin n → ℝ` equals the integral over
   `EuclideanSpace ℝ (Fin n)` (the measure-preserving equivalence
   `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`), so the inner product above is
   the Euclidean one. Each term is continuous with compact support, hence integrable, and the
   integral of the finite sum is the sum of the integrals.
4. **One term.** For fixed \(i,d,j\) the outside factor is
   \(K(T)=p_{i,d}\prod_\alpha t_{i\alpha}^{\,d_\alpha-j_\alpha}\binom{d_\alpha}{j_\alpha}\cdot
   \exp(\sum_\alpha t_{i\alpha}b_{i\alpha})\). By hypothesis 6 and the unimodularity of the
   exponential, eventually \(\lVert K(T)\rVert\le C\,r(T)^{\sum_\alpha(d_\alpha-j_\alpha)}\) with
   \(C=\lvert p_{i,d}\rvert\prod_\alpha\lvert B\rvert^{d_\alpha-j_\alpha}\binom{d_\alpha}{j_\alpha}\ge0\).
   The amplitude \(y\mapsto c_i(iy)\prod_\alpha(-1)^{j_\alpha}j_\alpha!\,a_{i\alpha}(iy)^{-j_\alpha-1}\)
   is complex differentiable in \(s=iy\) on the open set where \(s\in W\) and all \(a_{i\alpha}(s)\ne0\)
   (hypotheses 1, 2), hence smooth there (`Langlands.Analysis.contDiffOn_of_differentiableOn`),
   and so smooth in \(y\) on the open preimage \(U\); by hypothesis 9 the topological support of
   \(\beta\) lies in \(U\). Hypothesis 7 and the Cauchy–Schwarz inequality give
   \(\lVert\xi_i(T)\rVert\ge\kappa\,(2\pi(\lVert\Phi\rVert+1))^{-1}r(T)\) eventually, where \(\Phi\)
   is the identity map from the sup-norm space \(\mathbb R^n\) to Euclidean space. With these bounds
   `Langlands.Analysis.schwartzFourierOscillation` (one summand) shows that \(K(T)\) times the
   tested oscillatory integral tends to \(0\).
5. **Summation.** The finitely many limits add up to the conclusion.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics **426** (2023),
109107: (7.9)–(7.12) and Theorem 7.1 on journal pp. 25–26, Lemma 7.6 on journal p. 32. The
published PDF is `delorme-2023-spectral-theorem-langlands`, SHA-256
`9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.
