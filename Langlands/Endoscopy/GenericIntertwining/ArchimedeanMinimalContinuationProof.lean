import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMinimalContinuationStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMinimalCells
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalContinuationReduction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDerivedJacquetConvergence
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDerivedJacquetProof

/-! # Entire Jacquet families for minimal real principal series -/

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open _root_.MeasureTheory

universe u v b

/-- The Jacquet integral for minimal induction continues along all affine lines,
for every linear form on the irreducible unitary inducing space. -/
theorem minimalJacquetContinuation : MinimalJacquetContinuation.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R B P U c χ δ μ hc hP hu hi
  by_cases hμ : μ = 0
  · subst μ
    refine ⟨fun _ => 0, ⟨0, ?_⟩, fun _ _ _ _ => analyticOnNhd_const (v := (0 : ℂ))⟩
    intro x _ F
    have hz : integrand c χ (0 : Module.Dual ℂ δ.Space) F = 0 := by
      funext n
      simp [integrand]
    rw [hz, integral_zero']
    exact ⟨integrable_zero _ _ _, rfl⟩
  have : FiniteDimensional ℂ δ.Space := finiteDimensional_of_minimal hP hu hi
  let ℓ : δ.Space →L[ℂ] ℂ := ⟨μ, μ.continuous_of_finiteDimensional⟩
  have hℓ : ℓ ≠ 0 := fun h => hμ (congrArg ContinuousLinearMap.toLinearMap h)
  have hw : SmoothWhittaker c χ δ μ := hc.smooth_of_minimal hP hℓ
  obtain ⟨t, ht⟩ := derivedJacquetConvergence B P c χ δ μ hc hu hw
  exact derivedJacquetContinuation B P c χ δ μ t hc hu hw ht

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
