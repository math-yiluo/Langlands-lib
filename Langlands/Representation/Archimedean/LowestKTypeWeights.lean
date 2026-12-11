import Langlands.Representation.Archimedean.LowestKTypeVector

/-!
# Minor weights of non-decreasing weight vectors

Every non-decreasing `w : Fin n → ℤ` is the vector of minor weights
`minorWeight c e i = e + ∑_{j : n - (j + 1) ≤ i} c_j` of some `c : Fin n → ℕ` and `e : ℤ`, and the
right weights of the minor monomial are the minor weights in the reversed order.
-/

noncomputable section

open Finset

set_option autoImplicit false

namespace Langlands.Archimedean.LowestKType

open ComplexLowestKType ComplexMinorProduct

variable {n : ℕ}

theorem minorWeight_succ (c : Fin n → ℕ) (e : ℤ) (i : ℕ) (hi : i + 1 < n) :
    minorWeight c e ⟨i + 1, hi⟩ =
      minorWeight c e ⟨i, by omega⟩ + (c ⟨n - (i + 2), by omega⟩ : ℤ) := by
  unfold minorWeight
  rw [add_assoc]
  congr 1
  have hset : univ.filter (fun j : Fin n => n - (j + 1) ≤ i + 1) =
      insert ⟨n - (i + 2), by omega⟩ (univ.filter (fun j : Fin n => n - (j + 1) ≤ i)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    have := j.isLt
    omega
  have hnot : (⟨n - (i + 2), by omega⟩ : Fin n) ∉
      univ.filter (fun j : Fin n => n - (j + 1) ≤ i) := by
    simp only [mem_filter, mem_univ, true_and]
    omega
  rw [hset, sum_insert hnot, add_comm]

theorem minorWeight_zero_of (c : Fin n → ℕ) (e : ℤ) (h0 : 0 < n)
    (hc : c ⟨n - 1, by omega⟩ = 0) : minorWeight c e ⟨0, h0⟩ = e := by
  unfold minorWeight
  have hset : univ.filter (fun j : Fin n => n - (j + 1) ≤ ((⟨0, h0⟩ : Fin n) : ℕ)) =
      {⟨n - 1, by omega⟩} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
    have := j.isLt
    omega
  rw [hset, sum_singleton, hc]
  simp

/-- **Every non-decreasing weight vector is a vector of minor weights.** -/
theorem exists_minorWeight (w : Fin n → ℤ) (hw : Monotone w) :
    ∃ (c : Fin n → ℕ) (e : ℤ), ∀ k, minorWeight c e k = w k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => 0, 0, fun k => k.elim0⟩
  set c : Fin n → ℕ := fun j => if h : (j : ℕ) + 1 < n then
    (w ⟨n - 1 - j, by omega⟩ - w ⟨n - 2 - j, by omega⟩).toNat else 0 with hcdef
  refine ⟨c, w ⟨0, hn⟩, fun k => ?_⟩
  obtain ⟨i, hi⟩ := k
  induction i with
  | zero =>
    have hcond : ¬ (n - 1 + 1 < n) := by omega
    exact minorWeight_zero_of c _ hn (by simp only [hcdef, hcond, dite_false])
  | succ i ih =>
    rw [minorWeight_succ c _ i hi, ih (by omega)]
    have hle : w ⟨i, by omega⟩ ≤ w ⟨i + 1, hi⟩ := hw (Fin.mk_le_mk.mpr (by omega))
    have hcv : (c ⟨n - (i + 2), by omega⟩ : ℤ) = w ⟨i + 1, hi⟩ - w ⟨i, by omega⟩ := by
      have hcond : n - (i + 2) + 1 < n := by omega
      simp only [hcdef, hcond, dite_true]
      have h1 : (⟨n - 1 - (n - (i + 2)), by omega⟩ : Fin n) = ⟨i + 1, hi⟩ := by
        ext; simp; omega
      have h2 : (⟨n - 2 - (n - (i + 2)), by omega⟩ : Fin n) = ⟨i, by omega⟩ := by
        ext; simp; omega
      rw [h1, h2, Int.toNat_of_nonneg (sub_nonneg.mpr hle)]
    rw [hcv]
    ring

/-- The right weights are the minor weights in the reversed order. -/
theorem rightWt_eq_minorWeight_rev (c : Fin n → ℕ) (e : ℤ) (p : Fin n) :
    rightWt c e p = minorWeight c e (Fin.rev p) := by
  unfold rightWt minorWeight
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [mem_filter, mem_univ, true_and, Fin.val_rev, Fin.le_def]
  have := j.isLt
  have := p.isLt
  omega

theorem ofFn_comp_revPerm {α : Type*} (f : Fin n → α) :
    List.ofFn (f ∘ Fin.revPerm) = (List.ofFn f).reverse := by
  apply List.ext_getElem (by simp)
  intro m h1 h2
  simp only [List.getElem_ofFn, Function.comp_apply, Fin.revPerm_apply, List.getElem_reverse,
    List.length_ofFn]
  congr 1
  ext
  simp only [Fin.val_rev]
  simp at h1
  omega

end Langlands.Archimedean.LowestKType
