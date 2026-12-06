import Langlands.Representation.NormalizedIntertwining.RefinementHolomorphy
import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPoint

/-!
# Transfer of holomorphy and nonvanishing from the pointwise comparison

The pointwise comparison for permutations of whole blocks implies the refinement step
in the proof of Mœglin–Waldspurger, Proposition I.10.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- The pointwise refinement comparison transfers holomorphy and nonvanishing. -/
theorem refinementHolomorphy_of_pointwise
    (comparison : RefinedIntertwiningAtPointStatement.{uF, uV}) :
    RefinementHolomorphyStatement.{uF, uV} := by
  intro p hp F ψ ν N B π hπ S ρ v hρ hIso s
  dsimp only
  intro hFine σ
  obtain ⟨hFineHolomorphic, hFineNonzero⟩ := hFine (refinedPermutation B S σ)
  obtain ⟨hCoarseHolomorphic, hValues⟩ :=
    comparison p F ψ ν N B π S ρ v hπ hρ hIso σ s hFineHolomorphic
  refine ⟨hCoarseHolomorphic, ?_⟩
  intro A hA hZero
  obtain ⟨P, hP, hRegular⟩ := hFineHolomorphic
  have hValue : IsNormalizedValue F ψ ν (refinedPermutation B S σ) _ _ (P.value _) :=
    ⟨P, hP, hRegular, rfl⟩
  obtain ⟨sourceEquiv, targetEquiv, hCompare⟩ := hValues A (P.value _) hA hValue
  apply hFineNonzero (P.value _) hValue
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  obtain ⟨g, rfl⟩ := sourceEquiv.surjective f
  change (P.value _) (sourceEquiv g) = 0
  calc
    _ = targetEquiv (A g) := hCompare g
    _ = 0 := by simp [hZero]

end Langlands.NormalizedIntertwining
