import Langlands.Endoscopy.Generic.EvenShift

/-! # Polarization for the rational even orthogonal Whittaker character -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open EvenOrthogonal EvenShift
universe v

/-- The positive projection discards all entries within the binary plane.
Its kernel and range are complementary for the alternating form at the shift. -/
def EvenProjectionStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (d c : Fˣ),
    let Y := lieSpace m d
    let β := (c : F) • lieTrace m d
    ∃ (x : Y) (b : Y →+ Y →+ Y) (D q : Module.End F Y),
      x.val = (2 : F)⁻¹ • shift m F ∧
      IsNilpotent x.val ∧ x.val ^ (2*m) ≠ 0 ∧ EvenNegative.{v} m d x.val ∧
      (∀ z y, (b z y).val = z.val * y.val - y.val * z.val) ∧
      (∀ z, (D z).val = x.val * z.val - z.val * x.val) ∧
      (∀ z i j, (q z).val i j = if level i < level j then z.val i j else 0) ∧
      (∀ z, β x z = (c : F) * ∑ i : Fin m, z.val (left i) (next i)) ∧
      (∀ z y, β (D z) y = β x (b z y)) ∧
      (∀ z, q (q z) = q z) ∧ (∀ z y, β (D z) y = -β (D y) z) ∧
      (∀ z y, β (D (q z)) y = β (D z) (y - q y)) ∧
      (∀ z, D z = 0 → q z = 0) ∧ (∀ z, q z = 0 → β x z = 0)

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.EvenProjectionStatement
