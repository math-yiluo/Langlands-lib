# Covariant exchange for Weyl inversion coordinates

The source parabolic and the Weyl-conjugated target parabolic have a common
block Levi. The function `weylPairingCoefficient` on this Levi is the product
of the square roots of their moduli, with the target modulus pulled back
along the Weyl conjugation.

The theorem `integral_exchange_weylCoordinates` applies to a complex-valued
function on the ambient general linear group over a p-adic field. The
function transforms on the left by `weylPairingCoefficient` under the common
Levi and is invariant under left translation by every `commonRadicalPoint`.
It is invariant under right translation by an open subgroup, which gives
continuity. The theorem assumes absolute integrability in the forward
coordinates at each point of the integral maximal compact subgroup.
It equates the iterated integrals in the forward and reverse coordinates
over that compact subgroup. Both coordinate measures are products of the
same Borel additive Haar measure on the field. The outer integrals use the
restriction of a Borel left Haar measure on the ambient group.

The proof applies `CovariantIwasawaExchange.integral_exchange_covariant`.
The Iwasawa factorizations and integral splittings come from `WeylIwasawa`.
`WeylRadicalNormalization` and `LeviMeasure` give Haar measures with mass
one on the required integral parts. The three product pushforwards are
the Weyl radical measure factorizations. Inverse Levi conjugation on the
target radical and on the forward coordinates gives the factors
`targetLeviModulus` and `forwardInversionModulus`, respectively.
The identity `halfModuli_mul_forwardInversionModulus` says that multiplying
the pairing coefficient by the latter factor gives the former. Compactness
and right open-subgroup invariance upgrade pointwise forward integrability
to the product integrability required by the exchange theorem.
