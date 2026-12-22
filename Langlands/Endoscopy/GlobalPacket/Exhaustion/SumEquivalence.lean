import Langlands.Endoscopy.GlobalPacket.Exhaustion.TraceEquivalence
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Trace comparison with an indexed family of occurrences -/

noncomputable section
set_option autoImplicit false
open Langlands.Analysis.OperatorIdeals

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

universe u v w

/-- A summation of individual trace characters suffices for equivalence with
an external Hilbert sum. Repeated occurrences are separate indices. -/
def SumEquivalenceStatement : Prop :=
  TraceMatchStatement.{u,max v w} → TraceEquivalenceStatement.{u,max v w} →
  ∀ (H : Type u) (I : Type v) (K : I → Type w)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)] [∀ i, CompleteSpace (K i)]
    (A : NonUnitalStarSubalgebra ℂ ((H →L[ℂ] H) × (∀ i, K i →L[ℂ] K i))),
    (∀ a ∈ A, ∃ C : ℝ, ∀ i x, ‖a.2 i x‖ ≤ C * ‖x‖) →
    (∀ a ∈ A, IsTraceClass a.1 ∧ (∀ i, IsTraceClass (a.2 i)) ∧
      HasSum (fun i => operatorTrace (a.2 i)) (operatorTrace a.1)) →
    (∀ x : H, (∀ a ∈ A, a.1 x = 0) → x = 0) →
    (∀ i (y : K i), (∀ a ∈ A, a.2 i y = 0) → y = 0) →
    ∃ e : H ≃ₗᵢ[ℂ] lp K 2, ∀ a ∈ A, ∀ x i, e (a.1 x) i = a.2 i (e x i)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
