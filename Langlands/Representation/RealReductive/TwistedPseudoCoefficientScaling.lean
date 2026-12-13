import Langlands.Analysis.OperatorTraceProof
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

open Langlands.Analysis.OperatorIdeals MeasureTheory

set_option autoImplicit false

namespace Langlands.Shimura.ClozelRealPlace

/-- Scaling the test function scales the trace of the integrated operator by the same scalar. -/
theorem HasTrace.const_mul {X : Type*} [MeasurableSpace X] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {action : X → V →L[ℂ] V} {μ : Measure X} {f : X → ℂ} {B : V →L[ℂ] V} {t : ℂ}
    (hf : HasTrace action μ f B t) (a : ℂ) :
    HasTrace action μ (fun g => a * f g) B (a * t) := by
  obtain ⟨T, hT, htrace, hint⟩ := hf
  refine ⟨a • T, isTraceClass_smul a T hT, by rw [operatorTrace_smul a T hT, htrace], ?_⟩
  intro x
  obtain ⟨hI, hTx⟩ := hint x
  simp only [mul_smul]
  exact ⟨hI.smul a, by rw [_root_.smul_apply, hTx, integral_smul]⟩

end Langlands.Shimura.ClozelRealPlace
