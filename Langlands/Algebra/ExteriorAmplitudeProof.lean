import Langlands.Algebra.ExteriorAmplitude
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Dimension.Free

/-! # A nonzero top exterior operator and its successive factors -/

namespace Langlands.Algebra

universe u v w

open ExteriorAlgebra

/-- A nonzero free exterior module with a spanning family of pieces on which
generators lower degree by one has `finrank F V + 1` consecutive nonzero pieces. -/
theorem exteriorAmplitude : ExteriorAmplitudeStatement.{u,v,w} := by
  intro F _ V _ _ _ M _ _ _ _ _ _ G hspan hgrade
  let b := Module.finBasis F V
  let t := b.ExteriorAlgebra Finset.univ
  -- Faithfulness detects the top monomial on at least one spanning piece.
  obtain ⟨n, m, hm, hn⟩ : ∃ (n : ℤ) (m : M), m ∈ G n ∧ t • m ≠ 0 := by
    by_contra! h
    apply b.ExteriorAlgebra.ne_zero Finset.univ
    apply eq_of_smul_eq_smul (α := M)
    intro m
    rw [zero_smul]
    refine Submodule.iSup_induction G (motive := fun x => t • x = 0)
      (show m ∈ ⨆ n, G n by rw [hspan]; exact Submodule.mem_top) h (smul_zero _) ?_
    intro x y hx hy
    rw [smul_add, hx, hy, add_zero]
  -- Removing the leftmost factor leaves a product that still acts nontrivially.
  have chain (k : ℕ) (v : Fin k → V) (hne : ιMulti F k v • m ≠ 0) :
      ιMulti F k v • m ∈ G (n - k) ∧ ∀ j : ℕ, j ≤ k → G (n - j) ≠ ⊥ := by
    induction k with
    | zero =>
      simp only [ιMulti_zero_apply, one_smul, Nat.cast_zero, sub_zero] at hne ⊢
      refine ⟨hm, ?_⟩
      intro j hj
      rw [Nat.eq_zero_of_le_zero hj, Nat.cast_zero, sub_zero]
      exact (G n).ne_bot_iff.mpr ⟨m, hm, hne⟩
    | succ k ih =>
      rw [ιMulti_succ_apply, mul_smul] at hne ⊢
      obtain ⟨hmem, hchain⟩ := ih (Matrix.vecTail v) (fun h => hne (by rw [h, smul_zero]))
      have hlast := hgrade (v 0) _ _ hmem
      rw [sub_sub, ← Nat.cast_succ] at hlast
      refine ⟨hlast, ?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact (G _).ne_bot_iff.mpr ⟨_, hlast, hne⟩
      · exact hchain j (Nat.le_of_lt_succ hj)
  have hcard : (Finset.univ : Finset (Fin (Module.finrank F V))).card = Module.finrank F V := by
    simp
  unfold t at hn
  rw [basis_apply_ofCard b hcard] at hn
  exact ⟨n, (chain _ _ hn).2⟩

end Langlands.Algebra
