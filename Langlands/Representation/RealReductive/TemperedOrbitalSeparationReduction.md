# Tempered orbital separation from Cartan Fourier coefficients

`temperedOrbitalSeparation_of_extension_and_fourier` derives
`TemperedOrbitalSeparationStatement` from
`InvariantIntegralExtensionStatement` and
`CartanFourierCoefficientStatement`. The proof uses the descending-rank
argument of Arthur (1978), Theorem 2 and its Corollary (a), p. 388.

The dimension of the real Lie algebra bounds the split ranks. The
invariant integral extension supplies the smoothness and regular-set
agreement needed at each rank of `cartanOrbitalVanishes_of_fourier`.
The Cartan structure theorem gives a θ-stable conjugate of the fixed
Cartan at a regular element and the finite index of the fixed Cartan
subgroup in its centralizer. Conjugation transports the vanishing back
to the fixed Cartan. Comparing that quotient with the full centralizer
quotient gives vanishing with the specified measures.
