import Langlands.Stabilization.Local.WeightedReal.KTypeTrace
import Langlands.Stabilization.Local.WeightedReal.WeightedKernel

/-! # Trace of a weight lifted from the inducing space on compact types -/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.Analysis.IsotypicBlockTrace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z t

/-- A compact-type matrix acts as the fibre operator on the embedded type. -/
def ActsFibrewise {V E X : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace X] {μ : Measure X}
    {F : Submodule ℂ V} (L : Submodule ℂ F) (M : L →L[ℂ] L) (j : V →L[ℂ] Lp E 2 μ)
    (D : Submodule ℂ E) (W : D →ₗ[ℂ] E) : Prop :=
  ∀ x : L, ∀ᵐ k ∂μ, ∃ h : j x.val.val k ∈ D, W ⟨j x.val.val k, h⟩ = j (M x).val.val k

/-- On a finite-rank test taking values in the finite vectors, the block sum
is a trace. If the weight is lifted on each type, the same sum is the trace
of the fibre weight on the ordinary integrated diagonal. -/
def FiniteLiftStatement : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {K : Type v} [Group K] (F : Submodule ℂ V) (ρ : Representation ℂ K F)
    {I : Type w} (p : I → F →ₗ[ℂ] F) (hp : IsBlockFamily ρ p),
    letI := hp.fin
    ∀ ℓ : ∀ i, V →L[ℂ] (p i).range, (∀ i (x : F), (ℓ i x).val = p i x) →
    ∀ U : V →L[ℂ] V, FiniteDimensional ℂ U.toLinearMap.range → (∀ x, U x ∈ F) →
    ∀ M : ∀ i, (p i).range →L[ℂ] (p i).range,
    let a := fun i => weightedBlock (V := ↥(p i).range) (M i) (actionOnType _ (ℓ i) U)
    ∃ T : V →L[ℂ] V, IsTraceClass T ∧ HasSum a (operatorTrace T) ∧
      (∀ x i, ℓ i (T x) = M i (ℓ i (U x))) ∧
      ∀ {X : Type z} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
        [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        {E : Type t} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        [TopologicalSpace.SeparableSpace E]
        (j : V →L[ℂ] Lp E 2 μ) (r : Lp E 2 μ →L[ℂ] V), r.comp j = 1 →
      ∀ (D : Submodule ℂ E) (W : D →ₗ[ℂ] E), IsClosedWeight D W →
        (∀ i, ActsFibrewise (p i).range (M i) j D W) →
        (∀ x, ∀ᵐ k ∂μ, ∃ h : j (U x) k ∈ D, W ⟨j (U x) k, h⟩ = j (T x) k) ∧
        ∀ A : C(X × X, E →L[ℂ] E), continuousOperatorKernel μ A = (j.comp U).comp r →
          ∃ L : E →L[ℂ] E, IsTraceClass L ∧ HasSum a (operatorTrace L) ∧
            ∀ x, ∃ h : (∫ k, A (k, k) x ∂μ) ∈ D, W ⟨∫ k, A (k, k) x ∂μ, h⟩ = L x

end Langlands.Stabilization.Local.WeightedReal
