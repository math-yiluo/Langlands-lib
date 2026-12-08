import Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationCompositionReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockUniformModerateGrowthProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactPictureIndependence
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedAdmissibility

/-!
# Composition of presentations of archimedean unnormalized intertwining operators

Over `ℝ` and over `ℂ`, the integrability of majorants of intertwining integrals implies that
presentations of `M(σ₂, π, ·)` and of `M(σ₁, σ₂π, ·)` compose to a presentation of
`M(σ₁σ₂, π, ·)` when the lengths of `σ₁` and `σ₂` add. The proof applies the reduction
`unnormalizedPresentationCompositionReductionFor` to its three proved inputs. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

/-- **Composition of presentations of archimedean unnormalized intertwining operators** for
length-additive products, over `ℝ` and over `ℂ`. -/
theorem unnormalizedPresentationComposition : UnnormalizedPresentationComposition :=
  ⟨fun hMaj => unnormalizedPresentationCompositionReductionFor (blockUniformModerateGrowthFor ℝ)
      (compactPictureParameterIndependenceFor ℝ) inducedAdmissibilityFor hMaj,
    fun hMaj => unnormalizedPresentationCompositionReductionFor (blockUniformModerateGrowthFor ℂ)
      (compactPictureParameterIndependenceFor ℂ) inducedAdmissibilityFor hMaj⟩

end Langlands.NormalizedIntertwining.Archimedean
