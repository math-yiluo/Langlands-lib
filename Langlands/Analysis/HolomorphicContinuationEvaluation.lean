import Langlands.Analysis.HolomorphicSolutionContinuation
import Langlands.Analysis.HolomorphicSystemEvaluation

/-! # Evaluation on finite-dimensional families of holomorphic continuations -/

noncomputable section

open Set

set_option autoImplicit false

namespace Langlands.Analysis

universe u

variable {ι E : Type u} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {A : ι → (ι → ℂ) → E →L[ℂ] E} {U V : Set (ι → ℂ)}

/-- Evaluate the continuation component of a linear family of pairs, with zero
as the value off its domain. -/
def holomorphicContinuationEvaluation
    (φ : W →ₗ[ℂ] holomorphicSolutionContinuations A U V) (z : ι → ℂ) : W →L[ℂ] E := by
  classical
  exact if hz : z ∈ V then
    ((LinearMap.proj ⟨z, hz⟩).comp ((LinearMap.snd ℂ _ _).comp
      ((holomorphicSolutionContinuations A U V).subtype.comp φ))).toContinuousLinearMap
    else 0

theorem holomorphicContinuationEvaluation_apply
    (φ : W →ₗ[ℂ] holomorphicSolutionContinuations A U V) {z : ι → ℂ}
    (hz : z ∈ V) (v : W) :
    holomorphicContinuationEvaluation φ z v = (φ v).val.2 ⟨z, hz⟩ := by
  classical
  rw [holomorphicContinuationEvaluation, dite_eq_left hz]
  rfl

theorem differentiableOn_holomorphicContinuationEvaluation
    (φ : W →ₗ[ℂ] holomorphicSolutionContinuations A U V) :
    DifferentiableOn ℂ (holomorphicContinuationEvaluation φ) V := by
  apply differentiableOn_continuousLinearMap_of_apply
  intro v
  obtain ⟨⟨H, hH, hv⟩, _⟩ := (φ v).property
  refine hH.congr fun z hz => ?_
  rw [holomorphicContinuationEvaluation_apply φ hz, ← hv]

end Langlands.Analysis
