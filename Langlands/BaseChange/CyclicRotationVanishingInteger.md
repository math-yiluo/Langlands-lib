# Waldspurger's lemma V 7 for integer exponents prime to \(e\)

Let \(F\) be a nonarchimedean local field with ring of integers
\(\mathfrak o\), residue field \(k\) and uniformizer \(\varpi\). Let
\(m + 1 = es\), and let \(\zeta \in GL_{m+1}(F)\) be Waldspurger's element
(IV 1, printed p. 862), which is `iwahoriRotation`. For a block shape
\(\gamma\) of \(m + 1\), \(I_\gamma\) is `J0 F (blkOf γ)`, the preimage in
\(GL_{m+1}(\mathfrak o)\) of the standard parabolic subgroup
\(P_\gamma(k)\). For a block shape \(\alpha = (\alpha_1, \dots, \alpha_t)\)
of \(s\), \(\alpha^e\) is `repeatShape α e (m + 1) hN`, and
\(\alpha_1 + \dots + \alpha_i\) is `α.startN i`.

## Statement

`cyclicRotationVanishingInteger` proves
`CyclicRotationVanishingIntegerStatement`. Fix data as follows:

* \(m + 1 = es\) and a block shape \(\alpha\) of \(s\);
* an integer \(d\) prime to \(e\), stated as `IsCoprime d e` in
  \(\mathbb Z\), that is, \(\gcd(d, e) = 1\);
* a character \(\varepsilon : F^\times \to \mathbb C^\times\) that is
  trivial on the unit group \(\mathfrak o^\times\). In Lean this is the
  condition \(\varepsilon(u) = 1\) whenever `valuation F u = 1`, where
  `valuation F` is the multiplicative valuation of \(F\), whose value
  \(1\) on \(F^\times\) is taken exactly on \(\mathfrak o^\times\);
* an index \(i \le t\) with
  \(\varepsilon(\varpi)^{\alpha_1 + \dots + \alpha_i} \ne 1\);
* a distribution \(D\) on \(GL_{m+1}(F)\), that is, a \(\mathbb C\)-linear
  form on Schwartz–Bruhat functions (`Distribution`), with
  \[
    D\bigl(x \mapsto f(g x g^{-1})\bigr) = \varepsilon(\det g)\, D(f)
  \]
  for all \(g\) and \(f\).

Then \(D(f) = 0\) for the characteristic function \(f\) of
\(\zeta^{sd} I_{\alpha^e}\), where \(\zeta^{sd}\) is an integer power. In
Lean, \(f\) is any Schwartz–Bruhat function whose values are those of
`SubfieldOrbitalDescent.rotationCosetIndicator hπ (repeatShape α e (m + 1) hN) (s * d)`.

This extends `CyclicRotationVanishingStatement`, which is the same
statement for natural numbers \(d\) prime to \(e\), to negative \(d\).

### Relation to the source

Waldspurger, V 7 (printed pp. 872–873), states this for \(e \ge 1\),
\(d \in \mathbb Z\) and an \(\varepsilon\)-variant distribution, in
the setting of II 1 (\(F\) of characteristic zero, \(\varepsilon\) of
finite order \(r\)). The function \(f^{d,e}_\alpha\) there (IV 1,
printed p. 862) is \(\mathrm{mes}(I_{\alpha^e})^{-1}\) times the
characteristic function of \(\zeta^{nd/e} I_{\alpha^e}\), and
\(nd/e = sd\). The Lean statement uses the characteristic function itself.
Since \(\mathrm{mes}(I_{\alpha^e})\) is positive and finite and \(D\) is
\(\mathbb C\)-linear, \(D\) vanishes on one function exactly when it
vanishes on the other. By II 2 (printed p. 857),
\(D\) is \(\varepsilon\)-variant when
\(D[\mathrm{Ad}(g)f] = \varepsilon(\det g)^{-1} D(f)\). With
\(\mathrm{Ad}(g)f = f(g^{-1} \cdot g)\), this is the displayed condition
for \(g^{-1}\). The source assumes that \(\varepsilon\) is unramified of
order \(r\) (II 1, printed p. 856), so \(\varepsilon(\varpi)\) is a
primitive \(r\)-th root of unity. Its hypothesis is that some
\(\alpha_i\) is not divisible by \(r\). This holds exactly when some
partial sum \(\alpha_1 + \dots + \alpha_i\) is not divisible by \(r\),
that is, when
\(\varepsilon(\varpi)^{\alpha_1 + \dots + \alpha_i} \ne 1\). The statement
here allows any unramified \(\varepsilon\) and any \(e \ge 1\), but it
requires \(\gcd(d, e) = 1\). It does not cover exponents \(d\) with
\(\gcd(d, e) > 1\). Lemma V 11 (printed p. 877) applies V 7 under the
hypothesis \(\gcd(d, e) = 1\).

## Proof

The proof reduces to the case of natural exponents
(`cyclicRotationVanishing`) by translating by a central element.
Lemma V 7 is printed for integers \(d\) of either sign. Its orbit
comparison (printed p. 873) follows a single cycle of step \(d\)
through the \(e\) blocks; this cycle visits every block exactly when
\(\gcd(d, e) = 1\), which is the range covered here and the
hypothesis under which V 11 (printed p. 877) applies V 7. The source
does not reduce to natural exponents. Here the exponent is shifted
by a central power of \(\zeta\), as follows.

**Choice of exponent.** Let \(N = |d|\). Since \(e \ge 1\), the integer
\(d' = d + eN\) is nonnegative. It is prime to \(e\), because
\(d\) is (`IsCoprime.add_mul_left_left`).

**Central element.** By `iwahoriRotation_pow_card_eq_scalar`,
\(\zeta^{m+1}\) is the scalar matrix \(\varpi\). Hence
\(c = \zeta^{(m+1)N}\) is the scalar matrix \(\varpi^N\) and commutes with
every element of \(GL_{m+1}(F)\)
(`iwahoriRotation_pow_mul_card_commute`). Since \(s d' = sd + (m+1)N\),
\(\zeta^{sd'} = \zeta^{sd} c\), so
\(\zeta^{sd'} I_{\alpha^e} = c\, \zeta^{sd} I_{\alpha^e}\). The left
translate \(\varphi(x) = f(c^{-1} x)\) of \(f\) is therefore the
characteristic function of \(\zeta^{sd'} I_{\alpha^e}\).

**Translated distribution.** Put
\(D'(\psi) = D\bigl(x \mapsto \psi(c x)\bigr)\), the composite of \(D\)
with left translation by \(c^{-1}\). Because \(c^{-1}\) is central, left
translation by it commutes with conjugation by any \(g\)
(`pullback_conj_leftTranslate`). Hence \(D'\) satisfies the same
variance identity as \(D\).

**Conclusion.** The natural-exponent case applied to \(d'\), \(D'\) and
\(\varphi\) gives \(D'(\varphi) = 0\). Translating back,
\(D'(\varphi) = D(f)\), so \(D(f) = 0\).

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, Canad. J. Math. 43 (1991), no. 4,
852–896:
II 1–II 2 (printed pp. 856–857), IV 1 (printed p. 862), V 7 (printed
pp. 872–873) and V 11 (printed p. 877).
