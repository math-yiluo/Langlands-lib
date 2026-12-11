# Descending split rank for Cartan orbital integrals

`CartanOrbitalVanishes` is the vanishing of the regular integrals over a
Cartan quotient for all compatible Haar normalizations.
`HasSmoothCartanExtensions` records the part of invariant integral
extension used for this vanishing. It requires a smooth extension when
all regular orbital integrals on θ-stable Cartans of greater split rank
vanish.

`cartanOrbitalVanishes_of_fourier` assumes a common bound `N` for the
split ranks and uses strong induction on `N - splitRank 𝔥`.
The induction hypothesis supplies the larger-rank vanishing for the
extension. The Cartan Fourier coefficient formula then makes the
extension integrable and all its Fourier coefficients zero, by the
assumed vanishing of the tempered character pairings. Smoothness implies
continuity on the cover, so Fourier uniqueness makes the extension zero
everywhere. Lifting a regular Cartan element to the cover gives the
invariant integral at that point. Cancelling the real-root sign and the
Weyl denominator gives the required orbital vanishing.
