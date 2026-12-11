# Reduction of the Cartan Fourier coefficient formula to inducing data

The Schwartz weight bound gives integrability of the tempered character pairings. A smooth
invariant integral extension agrees with the extension of finite Schwartz seminorms on the
dense regular cover, so both extensions are equal and integrable.

Even characters and characters with a negative imaginary stabilizer give zero by the cover
symmetries. For the other characters, the proof uses the occurrence and signed expansion of
the compact Levi numerator. Recentring the expansion at the prescribed coefficient gives
the numerator used in the induced pairing. The split parameter has the prescribed differential
on the noncentral split directions and the exponent of the required central split character.

The Weyl pairing gives a fixed multiple of the induced regular character pairing. The regular
characters of the irreducible tempered summands add to the induced character, and the Schwartz
weight bound justifies integrating the finite sum.

In split rank at most one with noncentral parabolic split part, the compact
Levi differential is regular. The proof uses
`DiscreteSeriesCartanOccurrenceRankOneStatement` and
`DiscreteSeriesCartanExpansionRankOneStatement` for the Levi there.
For central split part the attaching Cartan is elliptic in the ambient
group. `cartanFourierCoefficientRankOne_of_ellipticCharacterData` assumes
ambient elliptic expansion and strengthened ambient occurrence in the form
of `HasUnitaryRhoCoverCoefficient` for each eligible cover character. This
predicate includes `IsUnitaryOnZeroGroup` for a limit witness in its given
Hilbert norm, beyond the occurrence assertion of S14.5(b). That unitarity
restricts to the zero Levi as the proof transports the witness and numerator
expansion to the compact Levi cover.

This follows the Fourier comparison in Shelstad (1979), Lemma 5.3, printed pp. 40–41, with
ordinary orbital integrals as in Bouaziz (1994), Corollary 3.3.2(c), printed p. 582. The
induced character and its Cartan numerator use Knapp (1986), §X.3, printed pp. 347–353.
