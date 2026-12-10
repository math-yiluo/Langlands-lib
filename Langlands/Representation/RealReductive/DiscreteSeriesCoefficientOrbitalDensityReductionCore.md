# From tempered separation to discrete-series coefficient orbital density

`discreteSeriesCoefficientOrbitalDensity_of_temperedOrbitalSeparation`
uses the inner type of connected real points and chooses Iwasawa
coordinates. The compact test restricts to a Schwartz function and
the coefficient is Schwartz by invariant differentiation and S6.7.
Submodule closure gives Schwartz membership of \(f=\phi|_{^{0}G}+cb\).

For any irreducible tempered representation with the required split
character, the regular character definition gives integrability of
\(\phi\Theta\). The discrete series is admissible and has a central
character, so S13.2 gives integrability of \(b\Theta\). Thus
\(f\Theta\) is integrable. If the tempered representation has the
required compact central action, the integral is zero by hypothesis.
Otherwise the common covariance of the test and inverse coefficient
under the compact central subgroup gives the vanishing by
`integral_mul_temperedCharacter_eq_zero_of_central_mismatch`.

These are the hypotheses of S14.9, which yields vanishing at every
regular element with every specified orbital measure. This implements
the S13.4 route in the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md).
The separation input corresponds to Arthur, *Harmonic analysis of
invariant distributions* (1978), Theorem 2 and Corollary (a), p. 388.
For the coefficient estimates in the semisimple case, see
Harish-Chandra, *Discrete series for semisimple Lie groups II* (1966),
Lemma 65 and Corollary 1, p. 77.
