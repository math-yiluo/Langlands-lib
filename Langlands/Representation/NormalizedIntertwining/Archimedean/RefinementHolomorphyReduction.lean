import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinementHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPoint

/-!
# Archimedean refinement holomorphy from the pointwise comparison

For `F = ℝ` and `F = ℂ`, the pointwise comparison of the normalized operators of a family of
blocks with those of a refinement (`RefinedIntertwiningAtPointFor`) implies the refinement
step in the proof of Mœglin–Waldspurger, Proposition I.10 (`RefinementHolomorphyFor`). See
the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

/-- For one archimedean field `F` with parameter system `S`, the pointwise comparison with a
refinement of the blocks implies holomorphy and nonvanishing through the refinement. -/
theorem refinementHolomorphyFor_of_refinedIntertwiningAtPointFor {F : Type} [RCLike F]
    [MeasurableSpace F] {S : ParameterSystem F}
    (comparison : RefinedIntertwiningAtPointFor F S) : RefinementHolomorphyFor F S := by
  intro a N B π hπ C ρ v hρ hIso s
  dsimp only
  intro hFine σ
  obtain ⟨hFineHolomorphic, hFineNonzero⟩ := hFine (refinedPermutation B C σ)
  obtain ⟨hCoarseHolomorphic, hValues⟩ :=
    comparison a N B π C ρ v hπ hρ hIso σ s hFineHolomorphic
  refine ⟨hCoarseHolomorphic, ?_⟩
  intro A hA hZero
  obtain ⟨P, hP, hRegular⟩ := hFineHolomorphic
  have hValue : IsNormalizedValue S a (refinedPermutation B C σ) _ _ (P.value _) :=
    ⟨P, hP, hRegular, rfl⟩
  obtain ⟨T₁, T₂, -, hT₁, -, -, hCompare⟩ := hValues A (P.value _) hA hValue
  apply hFineNonzero (P.value _) hValue
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  obtain ⟨g, rfl⟩ := hT₁.2 f
  calc (P.value _).1 (T₁ g) = T₂ (A.1 g) := hCompare g
    _ = 0 := by rw [hZero]; simp

/-- The archimedean pointwise comparison with a refinement of the blocks, for `GL_N(ℝ)` and
`GL_N(ℂ)`, implies the refinement step of MW Proposition I.10 for both fields. -/
theorem refinementHolomorphy_of_refinedIntertwiningAtPoint
    (comparison : RefinedIntertwiningAtPointStatement) : RefinementHolomorphyStatement :=
  ⟨refinementHolomorphyFor_of_refinedIntertwiningAtPointFor comparison.1,
    refinementHolomorphyFor_of_refinedIntertwiningAtPointFor comparison.2⟩

end Langlands.NormalizedIntertwining.Archimedean
