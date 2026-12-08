# The conjugated place trait for the Harris models

The prime-local PEL moduli problem and the normalized rational Harris problem use determinant conventions related by CM conjugation. This relation is recorded in `HarrisKottwitzGenericFibre.lean`, following Kottwitz, *Points on some Shimura varieties over finite fields*, §5, pp. 389–391, and Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, §III.1.

`cmPrimeLocalConjugation` extends the CM involution on the ring of integers to the localization away from the rational prime. The elements inverted in this localization come from rational integers and are fixed by the involution. The equality `primeLocalGenericMap_conjugation` follows by comparing the ring maps on the ring of integers before localization.

`cmConjugateTraitPoint` composes the place trait map with this prime-local conjugation. The generic point of the resulting trait gives the prime-local generic map preceded by the CM involution. Applying the composition isomorphism for categorical pullback to this identity gives `cmConjugateTraitGenericIso`. This identifies the generic fibre of the trait base change with the conjugated generic fibre of the original model and is natural in morphisms of prime-local schemes.
