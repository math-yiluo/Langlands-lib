import Langlands.Endoscopy.Generic.EvenLowerRank

/-! # The regular commutator rank in even orthogonal type -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Module EvenOrthogonal

/-- In size `2*m+2` every nilpotent skew matrix has index at most `2*m+1`.
Equality is equivalent to the regular commutator rank. -/
def EvenRegularRankStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (d : Fˣ) (x : lieSpace m d),
    IsNilpotent x.val → x.val ^ (2 * m + 1) = 0 ∧
    (finrank F (LinearMap.range
      ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp (lieSpace m d).subtype))
      = 2 * m * (m + 1) ↔ x.val ^ (2 * m) ≠ 0)

end Langlands.Endoscopy.Generic
