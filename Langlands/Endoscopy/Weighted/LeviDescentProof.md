# Proof of the Levi descent of weighted Lie integrals

`leviDescent` proves `LeviDescentStatement` of the module
`Langlands.Endoscopy.Weighted.LeviDescent`: the abstract Levi descent of the
weighted Lie integral of a unit test through a parabolic in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.4,
p. 146 after (4) to p. 147. The theorem carries the statement's universe
parameters in the statement's order. The proof uses all of the statement's
hypotheses and does not follow the paper's route. It is measure-theoretic
bookkeeping with lower integrals.

Write \(\mathfrak k\) for the set `lat`, \(H\) and \(H_M\) for the stabilizers of
\(e(x)\) in \(G\) and of \(x\) in \(M\), and \(w\), \(w_M\) for the Arthur
weights `arthurWeight μ (Y q)` and `arthurWeight μM (YM p)`.

1. **Unit tests as real indicators.** `orbitFunction_unitTest_eq` writes the
   orbit function of `unitTest S` as the complexification of the orbit function
   of the real indicator of \(S\). `orbitFunction_indicator_nonneg` shows that
   the latter is nonnegative. `measurable_orbitFunction_indicator` shows that it
   is measurable, as the real part of the measurable orbit function of the unit
   test. `arthurIntegral_unitTest_eq` then writes `arthurIntegral` of such a
   function \(r\) as the real part of the lower integral of
   \(\mathrm{ofReal}(w\,r)\). Its proof uses `integral_complex_ofReal` and
   `integral_eq_lintegral_of_nonneg_ae`. Arthur weights are nonnegative because
   they are real measures of sets.
2. **The Iwasawa formula and the `K`-integral.** The main lower-integral identity
   applies `IwasawaQuotientFormula` to
   \(\Phi(q) = \mathrm{ofReal}(w(q)\,1_{\mathfrak k}(q^{-1}e(x)))\), which is
   measurable by the measurability hypotheses. Fix a Levi point \(m\) and put
   \(Z = e(m^{-1}x)\). For \(u\in U\) and \(c\in K\), the equivariance of \(e\)
   gives \((f(m)uc)^{-1}e(x) = c^{-1}u^{-1}Z\). By the \(K\)-invariance of
   \(\mathfrak k\), the indicator equals \(1_{\mathfrak k}(u^{-1}Z)\). By the
   weight hypothesis, the weight at \(H f(m)uc\) equals \(w_M(H_M m)\). The
   \(K\)-integral of this function, constant in \(c\), is the constant, because
   \(dk\) is a probability measure.
3. **The unipotent change of variables.** The change-of-variables hypothesis
   at \(m\), applied to the measurable function
   \(\varphi(y) = \mathrm{ofReal}(w_M\,1_{\mathfrak k}(Z+y))\) and simplified by
   \(Z + (u^{-1}Z - Z) = u^{-1}Z\), turns the \(U\)-integral into
   \(\mathrm{ofReal}(|D^M(x)|^{1/2}/|D^G(e x)|^{1/2})\) times the
   \(\mathfrak n\)-integral of \(\mathrm{ofReal}(w_M\,1_{\mathfrak k}(Z+N))\).
4. **The splitting.** If \(Z\in\mathfrak k\), the splitting hypothesis makes the
   integrand the constant \(\mathrm{ofReal}(w_M)\) on
   \(\{N : N\in\mathfrak k\}\) and zero elsewhere, so by
   `lintegral_indicator_const` and volume one of \(\mathfrak k\cap\mathfrak n\)
   the integral is \(\mathrm{ofReal}(w_M)\). If \(Z\notin\mathfrak k\), the
   integrand vanishes. In both cases the integral is
   \(\mathrm{ofReal}(w_M\,1_{\mathfrak k}(Z))\), and \(1_{\mathfrak k}(Z)\) is the
   Levi orbit function of the indicator of \(e^{-1}(\mathfrak k)\) at \(H_M m\).
   Pulling the constant out by `lintegral_const_mul'` gives
   \[
   \int^- \mathrm{ofReal}(w\,1)\,d\nu =
   \mathrm{ofReal}\bigl(|D^M(x)|^{1/2}|D^G(e x)|^{-1/2}\bigr)
   \int^- \mathrm{ofReal}(w_M\,1)\,d\nu_M .
   \]
5. **Conclusion.** The ambient factor \(|D^G(e x)|^{1/2}\) is positive because
   the discriminant is nonzero and the normalized absolute value is positive on
   nonzero elements, so the discriminant quotient is nonnegative. Unfolding
   `weightedLieIntegral`, rewriting both integrals by step 1 and the identity
   of step 4, and taking `toReal` of the product (`ENNReal.toReal_mul`,
   `ENNReal.toReal_ofReal`) leaves
   \(|D^G(e x)|^{1/2}\cdot |D^M(x)|^{1/2}|D^G(e x)|^{-1/2}\, A =
   |D^M(x)|^{1/2} A\), which `field_simp` closes.
