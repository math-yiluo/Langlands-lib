# Existence of presentations of `M(σ, π, ·)` over `ℝ` and `ℂ`

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistenceProof`.

## Main statement

`Langlands.NormalizedIntertwining.Archimedean.unnormalizedPresentationExistence` proves
`UnnormalizedPresentationExistence` (module `UnnormalizedExistence`): for `F = ℝ` and
`F = ℂ` with their Borel σ-algebras, every Haar measure `μ` on `F`, every block shape `B` of
`N`, every family `π` of irreducible admissible blocks and every permutation `σ` of the blocks,
there is a meromorphic family `P : MeromorphicFamily π (permutedBlocks σ π) id
(permutedParameter σ)` with `IsUnnormalizedPresentation μ σ π P`. That is, `M(σ, π, s)` is
`den(s)⁻¹ num(s)` with an entire denominator that is not identically zero and entire
numerators that are `(𝔤, K)`-maps, and in a cone `Re(s_i - s_j) > c` on the inversions of `σ`
the standard intertwining integral (Mœglin–Waldspurger 1989, §I.1) converges absolutely and
equals `den(s)⁻¹ num(s)`. The theorem depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Proof

The theorem is
`unnormalizedPresentationExistence_of_principalSeriesDistributionQuotient` (module
`UnnormalizedAssembly`) applied to a proof of `PrincipalSeriesDistributionQuotient`, the
property that every irreducible admissible block of `GL_n(ℝ)` or `GL_n(ℂ)` is the image, on
`K`-finite vectors, of a principal series under finite combinations of right derivatives
integrated against finite measures on the maximal compact subgroup. Its two components come
from the module `BlockPrincipalSeriesQuotient`:

- over `ℝ`, `BlockPrincipalSeriesQuotient.principalSeriesDistributionQuotientFor_real`;
- over `ℂ`, `BlockPrincipalSeriesQuotient.principalSeriesDistributionQuotientFor_complex_of_banachExtension`
  applied to `complexPrincipalSeriesBanachExtension` (module
  `ComplexPrincipalSeriesBanachExtension`) at universe `0`, which proves
  `ComplexPrincipalSeriesBanachExtensionStatement`: the Banach extension property of the
  minimal principal series of `GL_n(ℂ)`.

The remaining inputs of the assembly (the Levi product transform of the induced distributional
quotients, the integrability of the intertwining integrands against the majorants, and the
existence of presentations for principal series induced from characters) are proved in the
modules `InducedDistributionQuotientProof`, `IntertwiningMajorantIntegrabilityProof` and
`PrincipalSeriesPresentation`, and the module `UnnormalizedAssembly` uses them directly; its
Markdown describes how they combine.
