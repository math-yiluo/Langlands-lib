import Langlands.Endoscopy.Tempered.SplitRegularStatement
import Mathlib.RingTheory.Nilpotent.Exp

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open scoped _root_.Matrix
universe u

/-- The pinned character on the full upper nilpotent Lie algebra by the
ordinary trace pairing with a rational conjugate of the opposite sum. -/
def SplitPinnedStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (b : Family) (n : ℕ),
    ∃ g : points b n F, g ∈ torus b n F ∧
    let Y := g.val.val * (∑ i : Fin n, negativeSimple b F i) * (g.val⁻¹).val
    Yᵀ * gram b n F + gram b n F * Y = 0 ∧ Y ^ size b n = 0 ∧
    ∀ X : Mat b n F, Xᵀ * gram b n F + gram b n F * X = 0 →
      (∀ i j, j ≤ i → X i j = 0) →
      X ^ size b n = 0 ∧ Matrix.trace (X * Y) = ∑ i : Fin n, X (row b i) (nextCol b i) ∧
      ∃ a : unipotent b n F, a.val.val.val = IsNilpotent.exp X ∧
        ∀ ψ : AddChar F ℂ, (whittaker b n ψ a).val = ψ (Matrix.trace (X * Y))

end Langlands.Endoscopy.SplitBC
