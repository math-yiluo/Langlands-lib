# Conjugation integrals of a spherical function on `GL_n(F)`

Let \(F\) be a nonarchimedean local field, \(G = \mathrm{GL}_n(F)\) with \(n > 0\),
\(K_0 = \mathrm{GL}_n(\mathcal O)\) (`integralRange`), \(\sigma\) the logarithmic
matrix height `matrixHeight` and \(|D(t)|\) the residue-normalized absolute value of
the Weyl discriminant `weylDiscriminant`. The integrals are lower Lebesgue
integrals in \([0,\infty]\).

## Statements

**Spherical averages.** Take a group with measurable multiplication and a left
and right invariant measure \(\mu\).

- `setLIntegral_mul_mul_eq`: two-sided translation \(z \mapsto kzk'\) preserves the
  integral over a measurable set \(\Omega\) invariant under it.
- `setLIntegral_mul_mul_eq_of_functionalEquation`: assume \(\mu\) is s-finite and
  \(K\) and \(\Omega\) are measurable, with \(0 < \mu(K) < \infty\).
  Let \(\xi\) be measurable with values in \([0,\infty]\) and satisfy the
  spherical functional equation \(\int_K \xi(xky)\,d\mu(k) = \mu(K)\,\xi(x)\xi(y)\).
  If \(\Omega\) is invariant under \(z \mapsto kzk'\) for \(k, k' \in K\), then
  \(\int_\Omega \xi(azb)\,d\mu(z) = \xi(a)\xi(b)\int_\Omega \xi\,d\mu\).

**Dominant torus elements.** `torus_mul_mul_inv_mem_integralRange`: conjugating an
integral upper triangular matrix by a dominant diagonal matrix
\(\operatorname{diag}(\varpi^{\lambda_1}, \dots, \varpi^{\lambda_n})\)
(\(\lambda\) antitone, \(|\varpi| \le 1\)) gives again an element of \(K_0\).

**Conjugation integrals on a compact set of a torus.**
`WeylTorus.exists_conjugation_lintegral_le`: let \(T\) be a rational maximal torus of
\(G\), \(S \subseteq T\) compact, \(\mu_G\) a Haar measure, and \(\xi \ge 0\) a
continuous function on \(G\) that is bi-invariant under \(K_0\), satisfies
\(\xi(g^{-1}) = \xi(g)\) and the functional equation
\(\int_{K_0}\xi(xky)\,d\mu_G(k) = \mu_G(K_0)\,\xi(x)\xi(y)\), and has
\(\int_G \xi^2 (1+\sigma)^{-d}\,d\mu_G < \infty\) for some \(d \ge 0\). Then there is
\(C \ge 0\) with
\[
\int_G \xi(y^{-1}ty)\,(1+\sigma(y))^{-d}\,d\mu_G(y) \le \frac{C}{\sqrt{|D(t)|}}
\]
for every \(t \in S\) with \(D(t) \ne 0\).

The hypotheses on \(\xi\) are those of Harish-Chandra's function \(\Xi\), as in
Waldspurger's *La formule de Plancherel pour les groupes p-adiques* (2003), II.1.
The functional equation is Lemma II.1.3. This estimate over a compact set of
torus parameters is an analogue of the orbital bound in Corollary 2 of Clozel's
*Invariant harmonic analysis on the Schwartz space of a reductive p-adic group*
(1991). The decay in this estimate is evaluated at the conjugating variable \(y\).

## The implemented proof

**Spherical averages.** The first statement is left and right invariance of
\(\mu\) applied to the indicator of \(\Omega\). For the second, average the integral
\(\int_\Omega \xi(a(kzk')b)\,d\mu(z)\) over \(k, k' \in K\): by the first statement it
equals \(\mu(K)^2 \int_\Omega \xi(azb)\,d\mu\). For each \(k\), exchange the
integrals in \(k'\) and \(z\) and apply the functional equation in \(k'\) to
obtain \(\mu(K)\xi(akz)\xi(b)\). Then exchange the integrals in \(k\) and \(z\)
and apply the equation in \(k\), yielding
\(\mu(K)^2\,\xi(a)\xi(b)\int_\Omega\xi\,d\mu\).

**Dominant torus elements.** \(K_0\) is the principal congruence level \(0\) of the
rank principal filtration (`integralRange_eq_rankPrincipalLevel_zero`), and
`torus_conj_mem_rankPrincipalLevel_of_upperTriangular` keeps an upper triangular
element of it in that level after conjugation by a dominant torus element.

**Conjugation integrals.** Let \(U\) be the integral upper triangular matrices, a
compact open subset of the upper triangular group.
`generalLinearCompactConjugationAverage` gives a compact \(\Omega\) and \(C\) with
\[
\int_{K_0} \varphi(k^{-1}tk)\,d\mu_G(k) \le \frac{C}{\sqrt{|D(t)|}}\int_\Omega \varphi\,d\mu_G
\]
for \(t \in S\) regular and measurable \(\varphi \ge 0\) invariant under left
multiplication by \(U\). Replace \(\Omega\) by its compact bi-\(K_0\)-invariant hull
\(\Omega' = K_0\Omega K_0\), and let \(M = \int_{\Omega'}\xi\,d\mu_G < \infty\).

*Inner average.* Fix \(y\) and write \(y^{-1} = k_1 a k_2\) by the Cartan
decomposition (`Cartan.exists_cartan`), \(a\) dominant diagonal. By the
bi-invariance of \(\xi\),
\(\xi(y^{-1}(k^{-1}tk)y) = \varphi((kk_2^{-1})^{-1} t (kk_2^{-1}))\) with
\(\varphi(z) = \xi(aza^{-1})\). The function \(\varphi\) is invariant under left
multiplication by \(U\), because \(aUa^{-1} \subseteq K_0\). The translation
\(k \mapsto kk_2^{-1}\) preserves \(K_0\). So the compact conjugation average and the
spherical average over \(\Omega'\) give
\[
\int_{K_0}\xi(y^{-1}k^{-1}tky)\,dk \le \frac{C}{\sqrt{|D(t)|}}\,\xi(a)\xi(a^{-1})\,M
= \frac{C}{\sqrt{|D(t)|}}\,\xi(y)^2\,M .
\]

*Outer integral.* Left invariance of \(\mu_G\) gives
\(\mu_G(K_0)\int_G f = \int_{K_0}\int_G f(ky)\,dy\,dk\) for
\(f(y) = \xi(y^{-1}ty)(1+\sigma(y))^{-d}\). Since \(\sigma\) is bounded by some
\(B_0\) on \(K_0\), \((1+\sigma(ky))^{-d} \le (1+B_0)^d(1+\sigma(y))^{-d}\)
(`one_add_rpow_neg_le_of_le_mul`). Exchanging the integrals and inserting the inner
average yields
\[
\mu_G(K_0)\int_G f\,d\mu_G \le (1+B_0)^d\,M\,\frac{C}{\sqrt{|D(t)|}}
\int_G \xi^2(1+\sigma)^{-d}\,d\mu_G ,
\]
and the last integral is finite by hypothesis.
