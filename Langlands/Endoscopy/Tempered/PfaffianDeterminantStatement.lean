import Langlands.Endoscopy.Tempered.PfaffianSumStatement

/-! # The square of the alternating sum in even orthogonal invariants -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped Matrix

universe u v

/-- The unnormalized alternating sum counts all orders and orientations
of the pairs. Its square determines the determinant, also at singular matrices. -/
def PfaffianDeterminantStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {ι : Type v} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (e : Option (Fin m) × Bool ≃ ι) (A : Matrix ι ι F), Aᵀ = -A →
    pfaffianSum e A ^ 2 = ((Nat.factorial (m + 1) : F) * 2 ^ (m + 1)) ^ 2 * A.det

end Langlands.Endoscopy.Tempered
