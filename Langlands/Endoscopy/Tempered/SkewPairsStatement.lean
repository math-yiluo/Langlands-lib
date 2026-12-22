import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Paired coordinates for a skew matrix of corank at most two -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped Matrix

universe u v

/-- In size `2*m+2` a skew matrix of rank at least `2*m` has `m`
standard skew pairs and one remaining pair in a suitable basis. -/
def SkewPairsStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {ι : Type v} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (e : Option (Fin m) × Bool ≃ ι) (A : Matrix ι ι F),
    Aᵀ = -A → 2 * m ≤ A.rank →
    ∃ g : Matrix ι ι F, IsUnit g ∧
      (∀ j k, j ≠ k → ∀ b c, (gᵀ * A * g) (e (j,b)) (e (k,c)) = 0) ∧
      (∀ j : Fin m, (gᵀ * A * g) (e (some j,false)) (e (some j,true)) = 1)

end Langlands.Endoscopy.Tempered
