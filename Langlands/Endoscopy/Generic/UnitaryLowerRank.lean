import Langlands.Endoscopy.Tempered.UnitaryTraceStatement

/-! # Commutator rank on the rational unitary Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Module UnitaryRegular

/-- A nilpotent matrix of index below the defining size has rational
unitary commutator rank strictly below the regular value. -/
def UnitaryLowerRankStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (a : Fˣ) [Fact (¬ IsSquare (a : F))]
    (n : ℕ) (x : lieSpace a n), 0 < n → x.val ^ (n - 1) = 0 →
    finrank F (LinearMap.range
      ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp (lieSpace a n).subtype))
      < n * (n - 1)

end Langlands.Endoscopy.Generic
