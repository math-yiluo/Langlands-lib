# Normalization strata and Picard components of the linear spectral curves

`Langlands.Ngo.Hitchin.linearSpectralStrata` proves
[`LinearSpectralStrataStatement`](LinearSpectralStrata.md), the
specialization of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), §5.1, pp. 90–91, to the universal linear
spectral curve of §4.4.1, p. 59. On the generically regular open of a
represented finite type linear Hitchin base, the positive-rank spectral
curve admits the universal normalization space with locally constant
invariants and closed upper defect strata on the base. Every geometric
fibre has framed kernel dimension equal to Serre's defect, a surjective
Picard pullback, and the multidegree isomorphism on components of
multiplicative torsors.

## The proof

The proof is a composition of results already in the Library.

- [`linearSpectralStrata_of_normalization`](LinearSpectralStrataReduction.md)
  proves `LinearSpectralStrataReductionStatement`. That statement says the
  target follows from `SpectralNormalizationStatement`,
  `NormalizationKernelStatement` and `NormalizationMultidegreeStatement`.
- `SpectralNormalizationStatement` is obtained by applying
  [`spectralNormalization_of_serreDeltaSpecialization`](SpectralNormalizationReduction.md)
  to [`Langlands.AlgebraicGeometry.serreDeltaSpecialization`](../../AlgebraicGeometry/SerreDeltaSpecializationProof.md),
  which proves `SerreDeltaSpecializationStatement`.
- [`Langlands.AlgebraicGeometry.normalizationKernel`](../../AlgebraicGeometry/NormalizationKernelProof.md)
  proves `NormalizationKernelStatement`.
- [`normalizationMultidegreeProof`](NormalizationMultidegreeProof.md) proves
  `NormalizationMultidegreeStatement`.

The theorem uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
