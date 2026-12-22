import Langlands.Endoscopy.GlobalPacket.Exhaustion.TraceMatch

/-! # Equivalence from the trace on a nondegenerate test algebra -/

noncomputable section
set_option autoImplicit false
open Langlands.Analysis.OperatorIdeals

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

universe u v

/-- On a joint star algebra with both actions nondegenerate, equality of the
trace characters gives a simultaneous unitary intertwiner. -/
def TraceEquivalenceStatement : Prop :=
  TraceMatchStatement.{u,v} →
  ∀ (H : Type u) (K : Type v)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : NonUnitalStarSubalgebra ℂ ((H →L[ℂ] H) × (K →L[ℂ] K))),
    (∀ a ∈ A, IsTraceClass a.1 ∧ IsTraceClass a.2 ∧ operatorTrace a.1 = operatorTrace a.2) →
    (∀ x : H, (∀ a ∈ A, a.1 x = 0) → x = 0) →
    (∀ y : K, (∀ a ∈ A, a.2 y = 0) → y = 0) →
    ∃ e : H ≃ₗᵢ[ℂ] K, ∀ a ∈ A, ∀ x, e (a.1 x) = a.2 (e x)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
