# Tempered bound for regular orbital integrals

`regularOrbitalIntegralTempered` proves `RegularOrbitalIntegralTemperedStatement`
for a real reductive group with independent algebra and group universes.
Assume the group is of inner type and fix Iwasawa coordinates and a Haar
measure on the zero group. For each element of the zero group that is
regular in the ambient group, the theorem bounds the orbital integral
of a nonnegative compactly supported real function by a constant times a
finite sum of Schwartz seminorms. The complexification of the function
must belong to the Harish-Chandra Schwartz space.

The proof applies `regularOrbitalIntegralTemperedReduction` with three inputs.

* `regularOrbitalConstantTerm` conjugates the regular element to one with
  θ-stable fixed Cartan algebra and writes the conjugate as $t\exp Y$
  in a Levi subgroup $L$. Here $t$ is elliptic regular in ${}^0L$.
  Integration on the centralizer quotient and substitution in the nilradical
  express the orbital integral as a positive finite multiple of the
  conjugation integral of the averaged constant term at $Y$. Using the
  centralizer quotient directly allows a disconnected Cartan subgroup
  even when some of its elements do not commute with the regular element.
* On each Levi, `ellipticOrbitalWeightReduction` applied to
  `ellipticOrbitalTempered` supplies an exponent
  $r\geq 0$ for which the integral of
  $\Xi_L(m^{-1}tm)(1+\sigma_L(m^{-1}tm))^{-r}$ over ${}^0L$ is finite.
  Multiplying this integral by the order-zero seminorm with exponent $r$
  bounds the conjugation integral of the slice at $Y$.
* `constantTermContinuity` makes the slice a Schwartz function and bounds
  that seminorm by a finite linear combination of ambient seminorms.
  The reduction chooses the words and exponents before the orbital
  measures. The multiplier from the quotient formula enters only the
  final constant, which may depend on the measures.

This derives the centralizer-quotient estimate in the spirit of Wallach,
*Real Reductive Groups I* (1988), Theorem 7.2.1, printed p. 231, and
§§7.4.3–7.4.10, printed pp. 244–250. The proof uses the elliptic
weight integral directly to estimate the slice.
