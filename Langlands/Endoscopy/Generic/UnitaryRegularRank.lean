import Langlands.Endoscopy.Generic.UnitaryLowerRank

/-! # The regular commutator rank in unitary type -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Module UnitaryRegular

/-- Among nilpotents of positive size the unitary commutator rank reaches
its regular value exactly for nilpotence index equal to the size. -/
def UnitaryRegularRankStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (a : Fˣ) [Fact (¬ IsSquare (a : F))]
    (n : ℕ) (x : lieSpace a n), 0 < n → IsNilpotent x.val →
    (finrank F (LinearMap.range
      ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp (lieSpace a n).subtype))
      = n * (n - 1) ↔ x.val ^ (n - 1) ≠ 0)

end Langlands.Endoscopy.Generic
