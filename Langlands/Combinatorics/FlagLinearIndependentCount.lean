import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Fin
import Mathlib.SetTheory.Cardinal.Finite

/-! # Linearly independent families adapted to a flag

Over a division ring `k` with `q` elements, let `W 0 ≤ W 1 ≤ ⋯` be an increasing sequence
of subspaces of a finite `k`-module. This module counts the linearly independent families
`(s_0, …, s_{r-1})` with `s_i ∈ W i`: there are `∏_{i < r} (|W i| - q^i)` of them
(`natCard_flag_linearIndependent`). Specialised to the coordinate flag of `k^m`, it counts the
invertible `m × m` matrices over a finite field whose column `b` vanishes in every row
`a ≥ h b`, for a monotone `h` with `h b ≤ m` (`natCard_isUnit_matrix_of_column_support`): there
are `∏_b (q^{h b} - q^b)` of them.
-/

namespace Langlands.Combinatorics

open Module Submodule

section Flag

variable {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V] [Finite V]

/-- The number of linearly independent families `s : Fin r → V` with `s i ∈ W i`, for an
increasing sequence of subspaces `W`, is `∏_{i < r} (|W i| - q^i)`. -/
theorem natCard_flag_linearIndependent (W : ℕ → Submodule k V) (hW : Monotone W) (r : ℕ) :
    Nat.card {s : Fin r → V // LinearIndependent k s ∧ ∀ i : Fin r, s i ∈ W i} =
      ∏ i : Fin r, (Nat.card (W i) - Nat.card k ^ (i : ℕ)) := by
  classical
  induction r with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩,
      ⟨⟨fun i => i.elim0, linearIndependent_empty_type, fun i => i.elim0⟩⟩⟩
  | succ r ih =>
    let F := {s : Fin r → V // LinearIndependent k s ∧ ∀ i : Fin r, s i ∈ W i}
    let e : {s : Fin (r + 1) → V // LinearIndependent k s ∧ ∀ i : Fin (r + 1), s i ∈ W i} ≃
        Σ s : F, {v : V // v ∈ W r ∧ v ∉ span k (Set.range s.1)} :=
      { toFun := fun s =>
          ⟨⟨Fin.init s.1, (linearIndependent_finSnoc.mp
              (by rw [Fin.snoc_init_self]; exact s.2.1)).1, fun i => s.2.2 i.castSucc⟩,
            ⟨s.1 (Fin.last r), s.2.2 (Fin.last r), (linearIndependent_finSnoc.mp
              (by rw [Fin.snoc_init_self]; exact s.2.1)).2⟩⟩
        invFun := fun p =>
          ⟨Fin.snoc p.1.1 p.2.1, linearIndependent_finSnoc.mpr ⟨p.1.2.1, p.2.2.2⟩,
            fun i => Fin.lastCases (by rw [Fin.snoc_last]; exact p.2.2.1)
              (fun j => by rw [Fin.snoc_castSucc]; exact p.1.2.2 j) i⟩
        left_inv := fun s => Subtype.ext (Fin.snoc_init_self s.1)
        right_inv := fun p =>
          Sigma.subtype_ext (Subtype.ext (by simp)) (by simp) }
    have hfib (s : F) :
        Nat.card {v : V // v ∈ W r ∧ v ∉ span k (Set.range s.1)} =
          Nat.card (W r) - Nat.card k ^ r := by
      have hsub : (span k (Set.range s.1) : Set V) ⊆ (W r : Set V) := by
        rw [SetLike.coe_subset_coe, span_le]
        rintro _ ⟨i, rfl⟩
        exact hW (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.2)) (s.2.2 i)
      have hcard : Nat.card (span k (Set.range s.1)) = Nat.card k ^ r := by
        rw [Module.natCard_eq_pow_finrank (K := k), finrank_span_eq_card s.2.1, Fintype.card_fin]
      have h1 : Nat.card {v : V // v ∈ W r ∧ v ∉ span k (Set.range s.1)} =
          ((W r : Set V) \ span k (Set.range s.1)).ncard :=
        Nat.card_coe_set_eq _
      rw [h1, Set.ncard_sdiff hsub (Set.toFinite _), ← hcard]
      rfl
    have : Fintype F := Fintype.ofFinite F
    rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun s _ => hfib s,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ih, smul_eq_mul,
      Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]

end Flag

section Matrix

variable {k : Type*} [Field k] {m : ℕ}

variable (k m) in
/-- The column vectors in `k^m` whose coordinates of index at least `n` vanish. -/
def columnSupport (n : ℕ) : Submodule k (Fin m → k) where
  carrier := {v | ∀ a : Fin m, n ≤ a → v a = 0}
  add_mem' hv hw a ha := by simp [hv a ha, hw a ha]
  zero_mem' a _ := rfl
  smul_mem' c v hv a ha := by simp [hv a ha]

theorem mem_columnSupport {n : ℕ} {v : Fin m → k} :
    v ∈ columnSupport k m n ↔ ∀ a : Fin m, n ≤ a → v a = 0 := Iff.rfl

theorem columnSupport_mono : Monotone (columnSupport k m) :=
  fun _ _ hnn' _ hv a ha => hv a (hnn'.trans ha)

/-- `columnSupport k m n` has `q ^ n` elements for `n ≤ m`. -/
theorem natCard_columnSupport [Finite k] {n : ℕ} (hn : n ≤ m) :
    Nat.card (columnSupport k m n) = Nat.card k ^ n := by
  classical
  let e : columnSupport k m n ≃ ({a : Fin m // (a : ℕ) < n} → k) :=
    { toFun := fun v a => v.1 a
      invFun := fun w => ⟨fun a => if ha : (a : ℕ) < n then w ⟨a, ha⟩ else 0,
        fun a ha => by simp [not_lt.mpr ha]⟩
      left_inv := fun v => by
        ext a
        dsimp only
        split_ifs with ha
        · rfl
        · exact (v.2 a (not_lt.mp ha)).symm
      right_inv := fun w => by
        funext a
        simp [a.2] }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := {a : Fin m // _}),
    Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hn]

/-- The number of invertible matrices over a finite field `k` whose column `b` vanishes in the
rows `a ≥ h b`, for a monotone `h` with `h b ≤ m`, is `∏_b (q^{h b} - q^b)`. -/
theorem natCard_isUnit_matrix_of_column_support [Finite k] (h : ℕ → ℕ) (hh : Monotone h)
    (hm : ∀ b : Fin m, h b ≤ m) :
    Nat.card {M : Matrix (Fin m) (Fin m) k // IsUnit M ∧ ∀ a b : Fin m, h b ≤ a → M a b = 0} =
      ∏ b : Fin m, (Nat.card k ^ h b - Nat.card k ^ (b : ℕ)) := by
  let e : {M : Matrix (Fin m) (Fin m) k // IsUnit M ∧ ∀ a b : Fin m, h b ≤ a → M a b = 0} ≃
      {s : Fin m → Fin m → k //
        LinearIndependent k s ∧ ∀ i : Fin m, s i ∈ columnSupport k m (h i)} :=
    Equiv.subtypeEquiv
      { toFun := fun M => M.transpose
        invFun := fun s => Matrix.transpose s
        left_inv := fun M => Matrix.transpose_transpose M
        right_inv := fun s => Matrix.transpose_transpose s }
      fun M => by
        refine and_congr (Matrix.linearIndependent_col_iff_isUnit (A := M)).symm ?_
        exact ⟨fun hM i a ha => hM a i ha, fun hM a b ha => hM b a ha⟩
  rw [Nat.card_congr e]
  exact (natCard_flag_linearIndependent (fun n => columnSupport k m (h n))
    (columnSupport_mono.comp hh) m).trans
    (Finset.prod_congr rfl fun b _ => by rw [natCard_columnSupport (hm b)])

end Matrix

end Langlands.Combinatorics
