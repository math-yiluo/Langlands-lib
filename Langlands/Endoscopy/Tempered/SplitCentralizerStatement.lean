import Langlands.Endoscopy.Tempered.SplitRegularStatement

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open scoped _root_.Matrix
universe u

/-- Infinitesimal isometries commuting with `Y` in the split matrix model. -/
def lieCentralizer {F : Type u} [Field F] {b : Family} {n : ℕ} (Y : Mat b n F) :
    Submodule F (Mat b n F) where
  carrier := {M | Mᵀ * gram b n F + gram b n F * M = 0 ∧ M * Y = Y * M}
  zero_mem' := by simp
  add_mem' {M N} hm hn := by
    obtain ⟨hm,hm'⟩ := hm
    obtain ⟨hn,hn'⟩ := hn
    simp only [Set.mem_ofPred_eq, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    rw [add_add_add_comm, hm, hn, hm', hn', add_zero]
    exact ⟨rfl, rfl⟩
  smul_mem' c M hm := by
    obtain ⟨hm,hm'⟩ := hm
    simp only [Set.mem_ofPred_eq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    rw [← smul_add, hm, hm', smul_zero]
    exact ⟨rfl, rfl⟩

/-- Nonzero simple coefficients give a regular nilpotent element. The odd powers
form a basis of its Lie centralizer. -/
def SplitCentralizerStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (b : Family) (n : ℕ)
    (c : Fin n → F), (∀ i, c i ≠ 0) →
    let Y := ∑ i : Fin n, c i • negativeSimple b F i
    let v : Fin n → Mat b n F := fun i => Y ^ (2 * i.val + 1)
    Yᵀ * gram b n F + gram b n F * Y = 0 ∧
    (∀ k : ℕ, Y ^ k = 0 ↔ size b n ≤ k) ∧ LinearIndependent F v ∧
    Submodule.span F (Set.range v) = lieCentralizer Y ∧ Module.finrank F (lieCentralizer Y) = n

end Langlands.Endoscopy.SplitBC
