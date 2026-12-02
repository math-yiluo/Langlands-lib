# Torus orbital integrals bounded by integrals over `GL_n(F)`

This module bounds orbital integrals over \(T\backslash \mathrm{GL}_n(F)\) by
integrals over the whole group, at the price of a power of
\(1 + |\log|D(t)||\).

## Statements

**Section estimate.** `IsCompatible.measure_mul_lintegral_le_setLIntegral`
concerns a closed subgroup \(H\) of a locally compact group \(G\) and a measure
\(\nu\) on \(H\backslash G\) compatible with Haar measures \(\mu_G\), \(\mu_H\)
(Weil's formula, `IsCompatible`). Let \(V \subseteq H\) be measurable and
\(A \subseteq G\) measurable. Assume every coset \(Hg\) contains a point \(sg\)
with \(V s g \subseteq A\). Then for every measurable \(\varphi \ge 0\) on
\(H\backslash G\),
\[
\mu_H(V) \int_{H\backslash G} \varphi \, d\nu \le \int_A \varphi(Hg)\, d\mu_G(g).
\]

**Torus orbital integrals.** `WeylTorus.exists_orbital_le_conjugation_lintegral`
concerns a rational maximal torus \(T\) of \(\mathrm{GL}_n(F)\), \(n > 0\), over a
nonarchimedean local field \(F\), with Haar measures \(\mu_G\), \(\mu_T\) and a
compatible measure \(\nu\) on \(T\backslash \mathrm{GL}_n(F)\). Let \(\sigma\) be
`matrixHeight`. It gives \(c < \infty\) and \(A \ge 0\) such that for every
regular \(t \in T\), every \(r \ge 0\) and every measurable \(f \ge 0\),
\[
\int_{T\backslash G} f(g^{-1}tg)\,(1+\sigma(g^{-1}tg))^{-r}\, d\nu
\le c\,\bigl((1+A)(1+|\log|D(t)||)\bigr)^{r}
\int_G f(y^{-1}ty)\,(1+\sigma(y))^{-r}\, d\mu_G(y).
\]

The module also proves `continuous_matrixHeight_of_pos` (the height is continuous
in positive rank) and the elementary inequality `one_add_rpow_neg_le_of_le_mul`:
if \(1 + a \le M(1+b)\) with \(a, b, r \ge 0\), then
\((1+b)^{-r} \le M^r (1+a)^{-r}\).

## The implemented proof

**Section estimate.** Write the integral over \(A\) as the integral over \(G\) of
\(\mathbf 1_A(g)\varphi(Hg)\) and apply Weil's formula
(`IsCompatible.lintegral_eq_lintegral_quotientAverageENNReal`): it equals the
integral over \(H\backslash G\) of the fibre averages
\(\int_H \mathbf 1_A(hg)\varphi(Hg)\,d\mu_H(h)\). For a coset \(Hg\) with section
point \(sg\), the integrand of the fibre average is \(\varphi(Hg)\) on the right
translate \(Vs\), and \(\mu_H(Vs) = \mu_H(V)\) by right invariance. Markov's
inequality (`mul_meas_ge_le_lintegral`) bounds \(\mu_H(V)\varphi(Hg)\) by the fibre
average.

**Torus orbital integrals.** `WeylTorus.exists_conjugator_matrixHeight_le` gives
\(C_A \ge 0\) with: every \(g\) has some \(s \in T\) such that
\(\sigma(sg) \le C_A(1 + \sigma(g^{-1}tg) + |\log|D(t)||)\). Fix a compact
neighbourhood \(L\) of \(1\) in \(T\), with \(\sigma \le B\) on \(L\), and let
\(V\) be its interior. Since elements of \(T\) commute with \(t\), \(vs g\) has the
same conjugate of \(t\) as \(g\). Hence every coset meets the set
\[
A = \{y : \sigma(y) \le B + C_A(1 + \sigma(y^{-1}ty) + |\log|D(t)||)\}
\]
in \(V s g\). On \(A\), \(1 + \sigma(y) \le (1 + B + C_A)(1 + |\log|D(t)||)(1 + \sigma(y^{-1}ty))\),
so `one_add_rpow_neg_le_of_le_mul` turns the weight
\((1+\sigma(y^{-1}ty))^{-r}\) into \(((1+B+C_A)(1+|\log|D(t)||))^r (1+\sigma(y))^{-r}\).
The section estimate then gives the claim with \(c = \mu_T(V)^{-1}\) and
\(A = B + C_A\).
