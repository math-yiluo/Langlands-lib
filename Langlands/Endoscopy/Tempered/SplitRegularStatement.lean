import Langlands.Endoscopy.Classical.SplitBC

noncomputable section

namespace Langlands.Endoscopy.SplitBC
open scoped _root_.Matrix
universe u

/-- Negative simple vector in the A.3 splitting. The short B root uses twice
    the transpose of the positive vector. -/
def negativeSimple (b : Family) {n : ℕ} (F : Type u) [Field F] (i : Fin n) : Mat b n F :=
  (if b = .oddSO ∧ i.val + 1 = n then (2 : F) else 1) • (rootVector b F i)ᵀ

/-- Trace pairing of the two opposite simple vectors. -/
def simpleTrace (b : Family) {n : ℕ} (F : Type u) [Field F] (i : Fin n) : F :=
  Matrix.trace (rootVector b F i * negativeSimple b F i)

/-- First half of the diagonal conjugator in the split symplectic and odd
    orthogonal cases. Positions start at zero. -/
def regularScale (b : Family) (n : ℕ) (F : Type u) [Field F] [CharZero F] : Fin n → Fˣ :=
  fun i => Units.mk0 (2 : F) two_ne_zero ^ (n - (i.val + 1) + if b = .oddSO then 2 else 0)

/-- The trace-normalized regular nilpotent element is conjugate under the
    rational torus to the sum from the opposite splitting. -/
def SplitRegularStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (b : Family) (n : ℕ),
    (∀ i : Fin n, simpleTrace b F i =
      if i.val + 1 < n then 2 else if b = .sp then 1 else 4) ∧
    ∃ g : points b n F, g ∈ torus b n F ∧ g.val = diagonal b (regularScale b n F) ∧
      g.val.val * (∑ i : Fin n, negativeSimple b F i) * (g.val⁻¹).val =
        ∑ i : Fin n, (simpleTrace b F i)⁻¹ • negativeSimple b F i

end Langlands.Endoscopy.SplitBC
