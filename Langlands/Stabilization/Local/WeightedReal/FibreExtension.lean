import Langlands.Stabilization.Local.WeightedReal.FiniteLift
import Langlands.Stabilization.Local.WeightedReal.PartialTrace

/-! # From compact-type identities to a closed weight on arbitrary vectors -/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.Analysis.IsotypicBlockTrace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

/-- A trace expansion gives enough scalar convergence to pass the closed
fibre graph from the individual types to every pair satisfying the projected
identities. This also identifies the Levi trace on a continuous kernel. -/
def FibreExtensionStatement : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {F : Submodule ℂ V} {I : Type v} (H : I → Submodule ℂ F) [∀ i, FiniteDimensional ℂ (H i)]
    (ℓ : ∀ i, V →L[ℂ] H i),
    (∀ U : V →L[ℂ] V, IsTraceClass U →
      HasSum (fun i => LinearMap.trace ℂ (H i) (actionOnType _ (ℓ i) U).toLinearMap)
        (operatorTrace U)) →
    ∀ (M : ∀ i, H i →L[ℂ] H i)
      {X : Type w} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      [TopologicalSpace.SeparableSpace E]
      (j : V →L[ℂ] Lp E 2 μ) (D : Submodule ℂ E) (W : D →ₗ[ℂ] E), IsClosedWeight D W →
      (∀ i, ActsFibrewise (H i) (M i) j D W) →
      (∀ x y : V, (∀ i, ℓ i y = M i (ℓ i x)) →
        ∀ᵐ k ∂μ, ∃ h : j x k ∈ D, W ⟨j x k, h⟩ = j y k) ∧
      ∀ (r : Lp E 2 μ →L[ℂ] V), r.comp j = 1 →
      ∀ (U T : V →L[ℂ] V), IsTraceClass T → (∀ x i, ℓ i (T x) = M i (ℓ i (U x))) →
      ∀ A : C(X × X, E →L[ℂ] E), continuousOperatorKernel μ A = (j.comp U).comp r →
        ∃ L : E →L[ℂ] E, IsTraceClass L ∧ operatorTrace T = operatorTrace L ∧
          HasSum (fun i => weightedBlock (V := ↥(H i)) (M i) (actionOnType _ (ℓ i) U))
            (operatorTrace L) ∧
          ∀ x, ∃ h : (∫ k, A (k, k) x ∂μ) ∈ D, W ⟨∫ k, A (k, k) x ∂μ, h⟩ = L x

end Langlands.Stabilization.Local.WeightedReal
