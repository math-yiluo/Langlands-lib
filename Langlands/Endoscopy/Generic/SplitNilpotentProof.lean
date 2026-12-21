import Langlands.Endoscopy.Generic.SplitNilpotent
import Langlands.Endoscopy.Generic.MatrixModulusProof
import Langlands.Endoscopy.Classical.SplitBCParabolic

/-! # Homogeneity exponents in the pinned split models -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open SplitBC
open scoped _root_.Matrix

/-- The split Gram matrices are symmetric in type B and alternating in type C. -/
theorem split_gram_transpose (F : Type) [Field F] (b : Family) (n : ℕ) :
    (gram b n F)ᵀ = gram b n F ∨ (gram b n F)ᵀ = -gram b n F := by
  cases b with
  | oddSO =>
    left
    ext i j
    have h : i = j.rev ↔ j = i.rev := Fin.rev_eq_iff.symm.trans eq_comm
    simp [gram, h]
  | sp =>
    right
    ext i j
    by_cases h : j = i.rev
    · subst j
      have hi : n ≤ i.rev.val ↔ ¬ n ≤ i.val := by
        have hlt : i.val < 2 * n := i.isLt
        change n ≤ 2 * n - (i.val + 1) ↔ ¬ n ≤ i.val
        omega
      simp only [Matrix.transpose_apply, gram, Matrix.of_apply, Fin.rev_rev, ite_true,
        Matrix.neg_apply, true_and, hi]
      split <;> simp_all
    · have h' : i ≠ j.rev := fun he => h (Fin.rev_eq_iff.mpr he).symm
      simp [gram, h, h']

/-- Specialize the matrix modulus to the given conjugation action. -/
theorem splitNilpotent : SplitNilpotentStatement := by
  intro F _ _ _ _ _ b n G _ _ _ _ x hx
  let _ := adjointAction b n F
  refine matrixModulus (gram b n F) G (lieSpace b n F) ?_ (split_gram_transpose F b n)
    (fun _ h => h.1) ?_ (fun _ => Iff.rfl) (fun _ _ => rfl) x hx
  · rw [← coe_gramUnit]
    exact (gramUnit b n F).isUnit
  · intro g hg hd
    refine ⟨hg, ?_⟩
    split
    · change GeneralLinear.determinant g = 1
      apply Units.ext
      exact hd
    · exact Subgroup.mem_top _

end Langlands.Endoscopy.Generic
