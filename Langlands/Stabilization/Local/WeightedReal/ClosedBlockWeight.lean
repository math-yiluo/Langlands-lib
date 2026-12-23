import Langlands.Stabilization.Local.WeightedReal.KTypeTrace
import Langlands.Stabilization.Local.WeightedReal.SmoothWeightedTrace

/-! # Closed operators from compact type weights -/

noncomputable section

open Langlands.Analysis.OperatorIdeals Langlands.Analysis.IsotypicBlockTrace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

/-- The maximal blockwise action is closed. A summable majorant for the weighted
components gives domain membership, and each trace class product has the weighted
block expansion. -/
def ClosedBlockWeightStatement : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {K : Type v} [Group K] (F : Submodule ℂ V) (ρ : Representation ℂ K F)
    {I : Type w} (p : I → F →ₗ[ℂ] F) (hp : IsBlockFamily ρ p),
    letI := hp.fin
    ∀ ℓ : ∀ i, V →L[ℂ] (p i).range, (∀ i (x : F), (ℓ i x).val = p i x) →
    (∀ U : V →L[ℂ] V, IsTraceClass U →
      HasSum (fun i => LinearMap.trace ℂ (p i).range (actionOnType _ (ℓ i) U).toLinearMap)
        (operatorTrace U)) →
    ∀ M : ∀ i, (p i).range →L[ℂ] (p i).range,
    ∃ (D : Submodule ℂ V) (W : D →ₗ[ℂ] V) (hF : F ≤ D),
      IsClosedWeight D W ∧
      (∀ x y : V, (∃ hx : x ∈ D, W ⟨x, hx⟩ = y) ↔ ∀ i, ℓ i y = M i (ℓ i x)) ∧
      (∀ x : F, W ⟨x, hF x.property⟩ ∈ F) ∧
      (∀ x : V, Summable (fun i => ‖M i‖ * ‖ℓ i x‖) →
        ∃ hx : x ∈ D, HasSum (fun i => (M i (ℓ i x)).val.val) (W ⟨x, hx⟩) ∧
          ‖W ⟨x, hx⟩‖ ≤ ∑' i, ‖M i‖ * ‖ℓ i x‖) ∧
      ∀ U A : V →L[ℂ] V, IsTraceClass A →
        (∀ x, ∃ hx : U x ∈ D, A x = W ⟨U x, hx⟩) →
        HasSum (fun i => weightedBlock (V := ↥(p i).range) (M i) (actionOnType _ (ℓ i) U))
          (operatorTrace A)

end Langlands.Stabilization.Local.WeightedReal
