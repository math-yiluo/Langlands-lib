import Langlands.Stabilization.Local.WeightedReal.SmoothWeightedTrace
import Langlands.Analysis.ContinuousOperatorKernel

/-! # Closed fibre weights and the trace of the integrated diagonal -/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

/-- In a compact model a closed weight acts on the coefficient space.
Its action passes through the kernel integral and the diagonal integral.
Trace class and the trace descend to the integrated weighted diagonal. -/
def WeightedKernelStatement : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (D : Submodule ℂ E) (W : D →ₗ[ℂ] E), IsClosedWeight D W →
    ∀ A B : C(X × X, E →L[ℂ] E),
      (∀ z v, ∃ h : A z v ∈ D, W ⟨A z v, h⟩ = B z v) →
    ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (i : H →L[ℂ] Lp E 2 μ) (p : Lp E 2 μ →L[ℂ] H), p.comp i = 1 →
    ∀ U T : H →L[ℂ] H, continuousOperatorKernel μ A = (i.comp U).comp p →
      (∀ v, ∀ᵐ x ∂μ, ∃ h : i (U v) x ∈ D, W ⟨i (U v) x, h⟩ = i (T v) x) →
      IsTraceClass T →
      let V := ∫ x, B (x, x) ∂μ
      continuousOperatorKernel μ B = (i.comp T).comp p ∧
      (∀ v, ∃ h : (∫ x, A (x, x) v ∂μ) ∈ D, W ⟨∫ x, A (x, x) v ∂μ, h⟩ = V v) ∧
      IsTraceClass V ∧ operatorTrace T = operatorTrace V

end Langlands.Stabilization.Local.WeightedReal
