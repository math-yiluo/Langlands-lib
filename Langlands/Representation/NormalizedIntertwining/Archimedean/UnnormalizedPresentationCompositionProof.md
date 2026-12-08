# Composition of presentations of archimedean unnormalized intertwining operators

## Statement

`Langlands.NormalizedIntertwining.Archimedean.unnormalizedPresentationComposition`
proves the statement `UnnormalizedPresentationComposition` of
`Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistenceInputs`.
For `F = ℝ` and for `F = ℂ`, each with its Borel σ-algebra, it is the
implication

```lean
IntertwiningMajorantIntegrabilityFor F → UnnormalizedPresentationCompositionFor F
```

`IntertwiningMajorantIntegrabilityFor F` is the integrability of majorants of
the intertwining integrals over `F`. `UnnormalizedPresentationCompositionFor F`
is the composition property of presentations of unnormalized intertwining
operators. Let `μ` be an additive Haar measure on `F`, `B` a block shape, `π` a
family of irreducible admissible blocks, and `σ₁, σ₂` permutations of the
blocks whose lengths add: the inversion set of `σ₁σ₂` has as many elements as
those of `σ₁` and `σ₂` together. If `M(σ₂, π, ·)` and `M(σ₁, σ₂π, ·)` have
presentations, then `M(σ₁σ₂, π, ·)` has one. A presentation of `M(σ, π, ·)` is
a `MeromorphicFamily` (a numerator over an entire, not identically zero,
scalar denominator, the numerator entire in the compact picture) that, on a
translated cone of parameters, is regular and equals the intertwining integral
(`IsUnnormalizedPresentation`).
This is the meromorphic form of property (J2) of J. Arthur, *Intertwining
operators and residues I. Weighted characters*, J. Funct. Anal. 84 (1989), §1.

## Proof

The statement module
`Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationCompositionInputs`
splits the statement into a reduction and three inputs. The proof applies the
reduction to the three inputs, all proved in the Library:

- `unnormalizedPresentationCompositionReductionFor`
  (module `...Archimedean.PresentationCompositionReduction`) proves
  `UnnormalizedPresentationCompositionReductionFor F`, the implication
  `BlockUniformModerateGrowthFor F → CompactPictureParameterIndependenceFor F →
  InducedAdmissibilityFor F → IntertwiningMajorantIntegrabilityFor F →
  UnnormalizedPresentationCompositionFor F`, for every `RCLike` field `F` with
  its Borel σ-algebra.
- `blockUniformModerateGrowthFor F` (module
  `...Archimedean.BlockUniformModerateGrowthProof`) proves uniform moderate
  growth: the `K`-finite functions of an irreducible admissible block are
  bounded by one fixed power of the height.
- `compactPictureParameterIndependenceFor F` (module
  `...Archimedean.CompactPictureIndependence`) proves that the compact pictures
  of the `K`-finite functions of `I(π, s)` do not depend on `s`.
- `inducedAdmissibilityFor` (module `...Archimedean.InducedAdmissibility`)
  proves that the block induction `I(π, s)` of admissible blocks is an
  admissible `(𝔤, K)`-module.

For `F = ℝ` and for `F = ℂ`, given the hypothesis
`IntertwiningMajorantIntegrabilityFor F`, the theorem applies the reduction to
these three inputs and to that hypothesis. The two implications form the
conjunction `UnnormalizedPresentationComposition`. The module itself contains
only this assembly; the mathematics is in the four modules above and the
modules they import.
