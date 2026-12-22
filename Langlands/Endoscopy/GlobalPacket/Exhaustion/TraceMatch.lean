import Langlands.Analysis.OperatorTrace
import Mathlib.Analysis.CStarAlgebra.Classes

/-! # A pair of vector states from equality of trace characters -/

noncomputable section
set_option autoImplicit false
open Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

universe u v

/-- A pair of trace class actions of a common test algebra. The algebra is
represented by the pairs of operators it gives, without adjoining an identity. -/
def TraceMatchStatement : Prop :=
  ∀ (H : Type u) (K : Type v)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : NonUnitalStarSubalgebra ℂ ((H →L[ℂ] H) × (K →L[ℂ] K))),
    (∀ a ∈ A, IsTraceClass a.1 ∧ IsTraceClass a.2 ∧ operatorTrace a.1 = operatorTrace a.2) →
    (∃ a ∈ A, a ≠ 0) →
    ∃ (x : H) (y : K), ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      ∀ a ∈ A, inner ℂ x (a.1 x) = inner ℂ y (a.2 y)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
