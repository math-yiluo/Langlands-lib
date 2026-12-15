# Kottwitz's Lemma 3.1 at regular semisimple points

`harrisRegularPseudoCoefficientStableOrbital` proves
`HarrisRegularPseudoCoefficientStableOrbitalStatement` for the Harris similitude
group. The regular case of R. Kottwitz, *On the λ-adic representations associated
to some simple Shimura varieties*, Invent. Math. 108 (1992), Lemma 3.1, p. 659,
expresses stable orbital integrals of a signed pseudo-coefficient in terms of
the coefficient representation. The character calculation uses the compact
Cartan formula of Harish-Chandra, *Discrete series for semisimple Lie groups. II*,
Acta Math. 116 (1966), §41, Theorem 16, p. 96.

The proof applies `harrisRegularPseudoCoefficientStableOrbitalDirectReduction`
to three results. First, `harrisRegularPseudoCoefficientOrdinaryOrbital`
applies to the given centrally covariant test function using the first clause
of `HasSignedPseudoCoefficientTraces`. Each ordinary representative of the
stable class is regular semisimple and has the same ellipticity as the original
element. On a non-elliptic class every summand therefore vanishes.

On an elliptic class the centralizer signs are one.
`harrisRegularEllipticCentralizerVolume` identifies each centralizer volume
with the common compact form volume. Writing \(s=(-1)^{n-1}\), the stable
integral is then
\[
  \frac{s}{\operatorname{vol}(M.\mathrm{compactForm})}
  \sum_i \Theta_{P_0}(\gamma_i^{-1}).
\]
Here the \(\gamma_i\) are the ordinary representatives in the stable class.
`harrisRegularEllipticCharacterSum` evaluates the sum as
\(s\,\operatorname{tr}(\xi(\gamma))\), where \(\xi\) is the coefficient
representation attached to \(\rho\). Since \(s^2=1\) and the compact form
sign is one at a regular semisimple point, this gives the elliptic value
in `HasRegularStableOrbitalValues`.
