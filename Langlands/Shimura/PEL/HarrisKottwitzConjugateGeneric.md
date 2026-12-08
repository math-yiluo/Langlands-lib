# The points of the conjugated generic fibre

The prime-local moduli problem and the normalized rational Harris problem have determinant conventions related by CM conjugation. The conventions and the comparison of the two moduli problems are stated in `HarrisKottwitzGenericFibre.lean`, following Kottwitz, *Points on some Shimura varieties over finite fields*, §5, pp. 389–391, and Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, §III.1.

For a smooth scheme over the prime-local base, `cmPrimeLocalConjugateGenericBase` first takes its generic fibre and then pulls it back along CM conjugation. Smoothness is preserved by both base changes. The relative dual existence and geometry premises show that the result lies in the category of admissible rational test schemes.

`cmPrimeLocalConjugateGenericPoints` represents the restriction of the scheme's point functor to admissible generic test schemes. It uses the two slice adjunctions between postcomposition and pullback, first for CM conjugation and then for the generic inclusion. The right-variable naturality of the adjunction gives `cmPrimeLocalConjugateGenericPoints_naturality`. For the generic moduli comparison, `cmConjugationBaseFunctorSquared` identifies two successive conjugations of a rational test scheme with the original test scheme by the identity of the underlying scheme.
