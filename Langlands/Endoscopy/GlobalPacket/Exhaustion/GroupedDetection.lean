import Langlands.Analysis.OperatorTraceOrthogonalCompression
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Detection by grouped traces of squares -/

open scoped InnerProductSpace
open Langlands.Analysis.OperatorIdeals

set_option autoImplicit false

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

universe u v w

/-- Compare traces on groups of selected spaces and on closed subspaces
inside them. The test and the group of labels may vary with the vector and
the tolerance in the approximation hypothesis. -/
def GroupedDetectionStatement : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : Type v} {I : J → Type w}
    (E : ∀ j, I j → Submodule ℂ H) [∀ j i, CompleteSpace (E j i)]
    (W : ∀ j i, Submodule ℂ (E j i)) [∀ j i, CompleteSpace (W j i)]
    (T : J → H →L[ℂ] H) (z : J → ℂ),
    (∀ j i, IsTraceClass (orthogonalCompression (E j i) (star (T j) * T j))) →
    (∀ j, HasSum (fun i : I j => operatorTrace
      (orthogonalCompression (E j i) (star (T j) * T j))) (z j)) →
    (∀ j, HasSum (fun i : I j => operatorTrace (E := W j i) (orthogonalCompression (W j i)
      (orthogonalCompression (E j i) (star (T j) * T j)))) (z j)) →
    (∀ j i (x : E j i), x ∈ (W j i)ᗮ → T j x.val = 0) ∧
    ∀ (C : Submodule ℂ H), IsClosed (C : Set H) →
      (∀ j i (x : E j i), x ∈ W j i → x.val ∈ C) →
      ∀ x : H, (∀ ε : ℝ, 0 < ε → ∃ j i, x ∈ E j i ∧ ‖x - (star (T j) * T j) x‖ < ε) →
        x ∈ C

end Langlands.Endoscopy.GlobalPacket.Exhaustion
