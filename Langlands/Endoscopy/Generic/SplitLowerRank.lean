import Langlands.Endoscopy.Tempered.SplitTraceStatement

/-! # A strict commutator rank bound in split types B and C -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open SplitBC

/-- Killing the penultimate power forces dimension below the principal orbit. -/
def SplitLowerRankStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (b : Family) (n : ℕ) (x : lieSpace b n F),
    0 < size b n → x.val ^ (size b n - 1) = 0 →
    Module.finrank F (LinearMap.range
      ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp (lieSpace b n F).subtype))
      < 2 * n ^ 2

end Langlands.Endoscopy.Generic
