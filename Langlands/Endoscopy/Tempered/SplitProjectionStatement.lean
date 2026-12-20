import Langlands.Endoscopy.Tempered.SplitTraceStatement
import Langlands.Endoscopy.Tempered.SplitRegularStatement

/-! # The triangular projection for the regular trace pairing -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC

/-- The strictly upper projection and the adjoint of an opposite regular sum
give complementary isotropic directions for the alternating trace pairing.
The lower direction contains the centralizer and annihilates the sum. -/
def SplitProjectionStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [TopologicalSpace F] (b : Family) (n : ℕ)
    (c : Fin n → F), (∀ i, c i ≠ 0) → ∀ X : lieSpace b n F,
    X.val = ∑ i : Fin n, c i • negativeSimple b F i →
    let β := lieTrace b n F
    ∃ (q : lieSpace b n F →L[F] lieSpace b n F) (d : lieSpace b n F →ₗ[F] lieSpace b n F),
      (∀ m i j, (q m).val i j = if i < j then m.val i j else 0) ∧
      (∀ m, (d m).val = X.val * m.val - m.val * X.val) ∧
      (∀ m, q (q m) = q m) ∧
      (∀ m y, β (d m) y = Matrix.trace (X.val * (m.val * y.val - y.val * m.val))) ∧
      (∀ m y, β (d m) y = -β (d y) m) ∧
      (∀ m y, β (d (q m)) y = β (d m) (y - q y)) ∧
      (∀ m, d m = 0 → q m = 0) ∧ (∀ m, q m = 0 → β X m = 0)

end Langlands.Endoscopy.SplitBC
