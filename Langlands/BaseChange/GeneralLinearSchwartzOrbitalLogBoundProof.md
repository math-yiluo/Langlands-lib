# Discriminant-normalized orbital integrals of `Ξ` with a logarithmic loss

## Statement

`generalLinearSchwartzOrbitalLogBound` proves
`GeneralLinearSchwartzOrbitalLogBoundStatement`. It combines
`generalLinearSchwartzOrbitalLogBound_of_twoBlockConstantTerm`, which proves the
statement from the hypothesis that `GLTwoBlockConstantTerm F` holds for every
nonarchimedean local field \(F\), with `glTwoBlockConstantTerm`, which proves that
hypothesis.

Let \(F\) be a nonarchimedean local field of characteristic zero, \(n > 0\),
\(G = \mathrm{GL}_n(F)\), and \(T\) a rational maximal torus of \(G\). Fix
Borel Haar measures \(\mu_G\) on \(G\) and \(\mu_T\) on \(T\), with \(\mu_T\)
right invariant. Let \(\nu\) be a measure on the left quotient \(T\backslash G\)
compatible with \(\mu_G\) and \(\mu_T\) in the sense of `IsCompatible`.
Write \(\Xi\) for the spherical function `rationalXi` transported to matrix
coordinates using the standard integral points and the upper Borel Iwasawa
pair. Write \(\sigma\) for `matrixHeight` and \(|D(t)|\) for the
residue-normalized absolute Weyl discriminant. Integrals are lower Lebesgue
integrals in \([0,\infty]\) (`ENNReal`), with real integrands and constants
embedded by `ENNReal.ofReal`.

There are \(r, C \ge 0\) and \(N \in \mathbb N\) with
\[
|D(t)|^{1/2}\int_{T\backslash G} \Xi(g^{-1}tg)\,(1+\sigma(g^{-1}tg))^{-r}\,d\nu(g)
\le C\,(1 + |\log|D(t)||)^N
\]
for every regular \(t \in T\) with \(0 \le \operatorname{ord}_F(\det t) < n\).
The construction gives the same estimate for every regular \(t \in T\) under
the same ambient hypotheses.

## Relation to Clozel's uniform bound

The theorem specializes Corollary 2 of Clozel's *Invariant harmonic analysis on
the Schwartz space of a reductive p-adic group* (1991), printed p. 106, to
\(\mathrm{GL}_n\), with \(C(1 + |\log|D(t)||)^N\) in place of the uniform
constant. The loss enters in `WeylTorus.exists_orbital_le_conjugation_lintegral`.
It uses a representative \(y\) of each left torus coset whose height is bounded
in terms of \(1+\sigma(y^{-1}ty)+|\log|D(t)||\). Transferring the decay weight
from the conjugate to the conjugator then contributes a power of
\(1+|\log|D(t)||\). The uniform bound is the proposition
`GeneralLinearSchwartzOrbitalBoundStatement`, given in a statement-only module.

## The two-block constant-term estimate

`GLTwoBlockConstantTerm F` is the constant-term estimate for \(\Xi\) on the two-block
Levi subgroups \(\mathrm{GL}_k(F)\times\mathrm{GL}_{n-k}(F)\) of \(\mathrm{GL}_n(F)\),
\(0 < k < n\) (Waldspurger, *La formule de Plancherel pour les groupes p-adiques*,
2003, Proposition II.4.5, in matrix coordinates): there are \(d' \ge 0\) and
\(c \ge 0\) with
\[
\delta_B(m)^{1/2}\int_{U_B}\Xi_n(mu)\,(1+\sigma(mu))^{-d'}\,du
\le c\,\Xi_k(m_1)\,\Xi_{n-k}(m_2)
\]
for every \(m = (m_1, m_2)\), where \(du\) is `orbitalDescentRadicalHaar`.

`glTwoBlockConstantTerm` obtains it from the Library's
`GeneralLinear.exists_blockConstantTerm_le`, which states the estimate for every block
shape \(B\) of \(n > 0\), every Haar measure on the unipotent radical and every decay
exponent \(d\) on the Levi, with right side
\(c\,\prod_i \Xi_{n_i}(m_i)\,(1+\sigma(\mathrm{lev}(m)))^{-d}\). Take the two-block
shape (\(n > 0\) because \(0 < k < n\)), the compactness of
\(\mathrm{GL}_a(\mathcal O)\) and the Iwasawa decomposition for every \(a\)
(`isCompact_glIntegralPoints`, `isIwasawaPair_glIntegralPoints`, so that its
\(\Xi_a\) is `glXi F a` by definition), the measure `orbitalDescentRadicalHaar` and
\(d = 0\). Replace the exponent \(d'\) by \(\max(d', 0)\), which only decreases the
integrand since \(1 + \sigma \ge 1\), and write the product over the two blocks as
\(\Xi_k(m_1)\,\Xi_{n-k}(m_2)\) (`Fin.prod_univ_two`).

## The implemented proof

The measurable structure is the Borel one, and \(\mu_G = \mu_G(K)\cdot\)`glHaar`
with \(K = \mathrm{GL}_n(\mathcal O)\) (`Measure.haarMeasure_unique`). The function
`rationalXi hK hI (e.symm ·)` is `glXi F n`.

`glConjugationBound` gives \(d, C_1, e \ge 0\) with
\(J_d(t) \le C_1(1+\sigma(t))^e/\sqrt{|D(t)|}\) for regular \(t \in T\).
`WeylTorus.exists_orbital_le_conjugation_lintegral` gives \(c < \infty\) and
\(A \ge 0\). Apply it with \(f = \Xi\,(1+\sigma)^{-e}\) and exponent \(d + e\). Its
left side is the orbital integral with \(r = d + 2e\), and its right side contains
\[
\int_G \Xi(w)\,(1+\sigma(w))^{-e}\,(1+\sigma(y))^{-e}\,(1+\sigma(y))^{-d}\,d\mu_G(y),
\qquad w = y^{-1}ty .
\]
Since \(t = y\,w\,y^{-1}\), \(\sigma(t) \le 2\sigma(y) + \sigma(w)\)
(`matrixHeight_conj_le`), hence \(1 + \sigma(t) \le 2(1+\sigma(w))(1+\sigma(y))\) and
\[
(1+\sigma(w))^{-e}(1+\sigma(y))^{-e} \le 2^e\,(1+\sigma(t))^{-e}.
\]
The remaining integral is \(\mu_G(K)\,J_d(t)\). The factor \((1+\sigma(t))^{-e}\)
cancels the factor \((1+\sigma(t))^{e}\) of the bound for \(J_d(t)\), and
\(|D(t)|^{1/2}\) cancels \(|D(t)|^{-1/2}\). What remains is
\[
c\,\mu_G(K)\,2^e\,C_1\,(1+A)^{d+e}\,(1+|\log|D(t)||)^{d+e},
\]
and \((1+|\log|D(t)||)^{d+e} \le (1+|\log|D(t)||)^{N}\) with \(N = \lceil d+e\rceil\).
