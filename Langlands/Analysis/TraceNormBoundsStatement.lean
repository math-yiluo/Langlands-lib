import Langlands.Analysis.OperatorTrace

/-! # Quantitative trace bounds for spectral expansions -/

set_option autoImplicit false

namespace Langlands.Analysis.OperatorIdeals

universe u v w z t

/-- Absolute diagonal domination, bounded composition between Hilbert spaces and
finite-rank series estimates for the trace norm defined by the left modulus. -/
def TraceNormBoundsStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ι : Type v) (b : HilbertBasis ι ℂ E) (A : E →L[ℂ] E),
    (IsTraceClass A →
      (‖operatorTrace A‖ ≤ ∑' i, ‖inner ℂ (b i) (A (b i))‖) ∧
      (∑' i, ‖inner ℂ (b i) (A (b i))‖) ≤ traceNormIn b A ∧
      ∀ (F : Type w) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (κ : Type z) (c : HilbertBasis κ ℂ F) (B : E →L[ℂ] F) (C : F →L[ℂ] E),
        IsTraceClass ((B.comp A).comp C) ∧
        traceNormIn c ((B.comp A).comp C) ≤ ‖B‖ * traceNormIn b A * ‖C‖) ∧
    (∀ (J : Type t) (T : J → E →L[ℂ] E),
      (∀ j, FiniteDimensional ℂ (T j).toLinearMap.range) →
      Summable (fun j => (Module.finrank ℂ (T j).toLinearMap.range : ℝ) * ‖T j‖) →
      HasSum T A → IsTraceClass A ∧
        traceNormIn b A ≤ ∑' j, (Module.finrank ℂ (T j).toLinearMap.range : ℝ) * ‖T j‖)

end Langlands.Analysis.OperatorIdeals
