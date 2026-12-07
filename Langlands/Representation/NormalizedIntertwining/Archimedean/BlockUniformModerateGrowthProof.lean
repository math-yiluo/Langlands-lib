import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockUniformGrowth
import Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationCompositionInputs

/-!
# Uniform moderate growth of the `K`-finite functions of irreducible admissible blocks

For an irreducible admissible block of `GL_n(F)`, `F = ℝ` or `ℂ`, one power of the height
`unitHeight` bounds every `K`-finite function. This is the empty-word case of
`BlockUniformGrowth.exists_uniform_hasWordGrowth`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

/-- Over any `RCLike` field, the `K`-finite functions of an irreducible admissible block are
bounded by constants times one fixed power of the height. -/
theorem blockUniformModerateGrowthFor (F : Type) [RCLike F] :
    BlockUniformModerateGrowthFor F := by
  intro n b hb
  obtain ⟨r, hr⟩ := BlockUniformGrowth.exists_uniform_hasWordGrowth b hb
  refine ⟨r, fun v hv => ?_⟩
  obtain ⟨C, -, hC⟩ := hr v hv []
  exact ⟨C, hC⟩

/-- Uniform moderate growth of the `K`-finite functions of irreducible admissible blocks over
`ℝ` and over `ℂ`. -/
theorem blockUniformModerateGrowth : BlockUniformModerateGrowth :=
  ⟨blockUniformModerateGrowthFor ℝ, blockUniformModerateGrowthFor ℂ⟩

end Langlands.NormalizedIntertwining.Archimedean
