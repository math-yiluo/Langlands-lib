import Langlands.Stabilization.Local.WeightedReal.WeightedKernel

/-! # Passing a closed fibre weight to the partial trace -/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

/-- The partial trace over a compact probability space recovers the weighted
integrated diagonal from the unweighted kernel and the action on vectors.
The weighted operator need only be trace class on the model. -/
def PartialTraceStatement : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (D : Submodule ℂ E) (W : D →ₗ[ℂ] E), IsClosedWeight D W →
    ∀ A : C(X × X, E →L[ℂ] E),
    ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (i : H →L[ℂ] Lp E 2 μ) (p : Lp E 2 μ →L[ℂ] H), p.comp i = 1 →
    ∀ U T : H →L[ℂ] H, continuousOperatorKernel μ A = (i.comp U).comp p →
      (∀ v, ∀ᵐ x ∂μ, ∃ h : i (U v) x ∈ D, W ⟨i (U v) x, h⟩ = i (T v) x) →
      IsTraceClass T →
      ∃ V : E →L[ℂ] E, IsTraceClass V ∧ operatorTrace T = operatorTrace V ∧
        (∀ B : E →L[ℂ] E, operatorTrace (B.comp V) =
          operatorTrace ((B.compLpL 2 μ).comp ((i.comp T).comp p))) ∧
        (∀ v, ∃ h : (∫ x, A (x, x) v ∂μ) ∈ D, W ⟨∫ x, A (x, x) v ∂μ, h⟩ = V v)

end Langlands.Stabilization.Local.WeightedReal
