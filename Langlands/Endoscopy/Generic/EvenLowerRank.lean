import Langlands.Endoscopy.Tempered.EvenTraceStatement

/-! # Lower nilpotent orbit rank for even special orthogonal groups -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open EvenOrthogonal Module

/-- A skew matrix annihilated by the power two below the dimension has
strictly smaller commutator rank than the principal orbit dimension. -/
def EvenLowerRankStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (d : Fˣ) (x : lieSpace m d),
    x.val ^ (2 * m) = 0 →
    finrank F (LinearMap.range
      ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp (lieSpace m d).subtype))
      < 2 * m * (m + 1)

end Langlands.Endoscopy.Generic
