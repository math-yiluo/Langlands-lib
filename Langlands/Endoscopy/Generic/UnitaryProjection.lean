import Langlands.Endoscopy.Generic.SignedShift
import Langlands.Endoscopy.Tempered.UnitaryTraceStatement

/-! # The ordinary unitary polarization -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open UnitaryRegular Tempered.TraceCartan

/-- Restriction of the signed triangular polarization to the unitary Lie algebra.
The trace form may be scaled by any nonzero base field element. -/
def UnitaryProjectionStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ) (c : Fˣ),
    let E := Extension a
    let Y := lieSpace a (n+1)
    let β := (c : F) • lieTrace a (n+1)
    let S := signedAdjoint (conjugation a) (n+1)
    (∀ v, v ∈ Y ↔ S v = -v) ∧
    ∃ (x : Y) (b : Y →+ Y →+ Y) (d q : Module.End F Y),
      x.val = opposite n E ∧ x.val = oppositeUnitShift (n+1) E ∧
      IsNilpotent x.val ∧ x.val ^ n ≠ 0 ∧
      (∀ m y, (b m y).val = m.val * y.val - y.val * m.val) ∧
      (∀ m, (d m).val = x.val * m.val - m.val * x.val) ∧
      (∀ m, (q m).val = strictUpperProjection F E (n+1) m.val) ∧
      (∀ y, β x y = (c : F) * (Algebra.trace F E (∑ j : Fin n, y.val j.castSucc j.succ) / 2)) ∧
      (∀ m y, β (d m) y = β x (b m y)) ∧
      (∀ m, q (q m) = q m) ∧ (∀ m y, β (d m) y = -β (d y) m) ∧
      (∀ m y, β (d (q m)) y = β (d m) (y - q y)) ∧
      (∀ z, d z = 0 → q z = 0) ∧ (∀ z, q z = 0 → β x z = 0)

end Langlands.Endoscopy.Generic
