import Langlands.Covering.KazhdanPatterson.WeylMatrices
import Mathlib.Algebra.BigOperators.Fin

/-!
# Column signs of the signed permutation matrices

For a permutation `σ` of `Fin n` the signed permutation matrix used in Matsumoto's
construction has column `k` equal to `colSign σ k` times the basis vector `e_{σ k}`, where
`colSign σ k = (-1)^{#{a < k : σ k < σ a}}` counts the inversions of `σ` ending in column `k`.
This module records how the column signs change when `σ` is multiplied by a simple
reflection on either side; these are the sign identities behind the relations
`N_{s_α} N_σ = N_{s_α σ}` and `N_σ N_{s_β} = N_{σ s_β}` up to diagonal signs (Tits).
-/

namespace Langlands.KazhdanPatterson.Matsumoto

open Finset Equiv

universe u

variable {F : Type u} [Field F] {n m : ℕ}

/-- The sign in column `k` of the signed permutation matrix of `σ`. -/
def colSign (σ : Perm (Fin n)) (k : Fin n) : Fˣ :=
  ∏ a : Fin n, if a < k ∧ σ k < σ a then -1 else 1

@[simp] theorem colSign_one (k : Fin n) : colSign (F := F) 1 k = 1 := by
  simp only [colSign, Perm.one_apply]
  refine prod_eq_one fun a _ => ite_eq_right ?_
  rintro ⟨h₁, h₂⟩
  exact lt_asymm h₁ h₂

theorem colSign_mul_self (σ : Perm (Fin n)) (k : Fin n) :
    colSign (F := F) σ k * colSign σ k = 1 := by
  rw [colSign, ← prod_mul_distrib]
  refine prod_eq_one fun a _ => ?_
  split_ifs <;> simp

theorem colSign_inv (σ : Perm (Fin n)) (k : Fin n) :
    (colSign (F := F) σ k)⁻¹ = colSign σ k :=
  inv_eq_of_mul_eq_one_right (colSign_mul_self σ k)

/-! ### Simple reflections -/

/-- The two positions of the simple root `i` are distinct. -/
theorem castSucc_ne_succ (i : Fin m) : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne

theorem simpleSwap_val (i : Fin m) (x : Fin (m + 1)) :
    ((simpleSwap i x : Fin (m + 1)) : ℕ) =
      if (x : ℕ) = (i : ℕ) then (i : ℕ) + 1 else if (x : ℕ) = (i : ℕ) + 1 then (i : ℕ)
        else (x : ℕ) := by
  rw [simpleSwap, Equiv.swap_apply_def]
  by_cases h₁ : x = i.castSucc
  · subst h₁; simp
  · by_cases h₂ : x = i.succ
    · subst h₂; simp [(castSucc_ne_succ i).symm]
    · have h₁' : (x : ℕ) ≠ i := fun h => h₁ (Fin.ext (by simpa using h))
      have h₂' : (x : ℕ) ≠ i + 1 := fun h => h₂ (Fin.ext (by simpa using h))
      simp [h₁, h₂, h₁', h₂']

@[simp] theorem simpleSwap_simpleSwap (i : Fin m) (x : Fin (m + 1)) :
    simpleSwap i (simpleSwap i x) = x := by
  simp [simpleSwap]

@[simp] theorem simpleSwap_mul_self (i : Fin m) : simpleSwap i * simpleSwap i = 1 := by
  simp [simpleSwap]

theorem simpleSwap_symm (i : Fin m) : (simpleSwap i).symm = simpleSwap i := by
  simp [simpleSwap]

theorem simpleSwap_castSucc (i : Fin m) : simpleSwap i i.castSucc = i.succ := by
  simp [simpleSwap]

theorem simpleSwap_succ (i : Fin m) : simpleSwap i i.succ = i.castSucc := by
  simp [simpleSwap]

/-- A simple reflection preserves the order of two positions unless they form its pair. -/
theorem simpleSwap_lt_iff (i : Fin m) {p q : Fin (m + 1)} (hpq : p ≠ q) :
    simpleSwap i q < simpleSwap i p ↔
      (q < p ↔ ¬((q = i.succ ∧ p = i.castSucc) ∨ (q = i.castSucc ∧ p = i.succ))) := by
  have hpq' : (p : ℕ) ≠ q := fun h => hpq (Fin.ext h)
  simp only [Fin.lt_def, simpleSwap_val, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

/-- Multiplying by a simple reflection on the left multiplies the column sign by a factor that is
`1` outside the two columns sent to the reflected pair. -/
theorem colSign_simpleSwap_mul (i : Fin m) (σ : Perm (Fin (m + 1))) (k : Fin (m + 1)) :
    colSign (F := F) (simpleSwap i * σ) k = colSign σ k *
      (if σ k = i.succ then (if σ.symm i.castSucc < k then -1 else 1)
        else if σ k = i.castSucc then (if σ.symm i.succ < k then -1 else 1) else 1) := by
  have key : ∀ a, (if a < k ∧ (simpleSwap i * σ) k < (simpleSwap i * σ) a then (-1 : Fˣ)
      else 1) = (if a < k ∧ σ k < σ a then -1 else 1) *
      (if a < k ∧ ((σ k = i.succ ∧ σ a = i.castSucc) ∨ (σ k = i.castSucc ∧ σ a = i.succ))
        then -1 else 1) := by
    intro a
    by_cases hak : a < k
    · have hne : σ a ≠ σ k := σ.injective.ne (ne_of_lt hak)
      rw [Perm.mul_apply, Perm.mul_apply]
      have hiff := simpleSwap_lt_iff i hne
      by_cases hD : (σ k = i.succ ∧ σ a = i.castSucc) ∨ (σ k = i.castSucc ∧ σ a = i.succ)
      · by_cases hlt : σ k < σ a <;> simp [hak, hD, hlt, hiff]
      · by_cases hlt : σ k < σ a <;> simp [hak, hD, hlt, hiff]
    · simp [hak]
  rw [colSign, colSign, prod_congr rfl (fun a _ => key a), prod_mul_distrib]
  congr 1
  by_cases h₁ : σ k = i.succ
  · rw [ite_eq_left h₁, Fintype.prod_eq_single (σ.symm i.castSucc)]
    · simp [h₁, castSucc_ne_succ]
    · intro a ha
      have ha' : σ a ≠ i.castSucc := fun h => ha (σ.eq_symm_apply.mpr h)
      simp [ha', h₁, (castSucc_ne_succ i).symm]
  · rw [ite_eq_right h₁]
    by_cases h₂ : σ k = i.castSucc
    · rw [ite_eq_left h₂, Fintype.prod_eq_single (σ.symm i.succ)]
      · simp [h₂]
      · intro a ha
        have ha' : σ a ≠ i.succ := fun h => ha (σ.eq_symm_apply.mpr h)
        simp [ha', h₂, castSucc_ne_succ]
    · rw [ite_eq_right h₂]
      refine prod_eq_one fun a _ => ?_
      simp [h₁, h₂]

/-- Positions compared before and after a simple reflection: the comparison of `s b` with `k`
and of `b` with `s k` differ only at the reflected pair. -/
theorem simpleSwap_lt_iff_lt_simpleSwap (j : Fin m) (b k : Fin (m + 1)) :
    (simpleSwap j b < k ↔ b < simpleSwap j k) ↔
      ¬((k = j.castSucc ∧ b = j.castSucc) ∨ (k = j.succ ∧ b = j.succ)) := by
  simp only [Fin.lt_def, simpleSwap_val, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

/-- Multiplying by a simple reflection on the right moves the column signs and multiplies them
by a factor that is `1` outside the two reflected columns. -/
theorem colSign_mul_simpleSwap (j : Fin m) (σ : Perm (Fin (m + 1))) (k : Fin (m + 1)) :
    colSign (F := F) (σ * simpleSwap j) k = colSign σ (simpleSwap j k) *
      (if k = j.castSucc then (if σ j.succ < σ j.castSucc then -1 else 1)
        else if k = j.succ then (if σ j.castSucc < σ j.succ then -1 else 1) else 1) := by
  have hre : colSign (F := F) (σ * simpleSwap j) k =
      ∏ b : Fin (m + 1), if simpleSwap j b < k ∧ σ (simpleSwap j k) < σ b then -1 else 1 := by
    rw [colSign, ← Equiv.prod_comp (simpleSwap j)]
    simp [Perm.mul_apply]
  have key : ∀ b, (if simpleSwap j b < k ∧ σ (simpleSwap j k) < σ b then (-1 : Fˣ) else 1) =
      (if b < simpleSwap j k ∧ σ (simpleSwap j k) < σ b then -1 else 1) *
      (if ((k = j.castSucc ∧ b = j.castSucc) ∨ (k = j.succ ∧ b = j.succ)) ∧
          σ (simpleSwap j k) < σ b then -1 else 1) := by
    intro b
    have hiff := simpleSwap_lt_iff_lt_simpleSwap j b k
    by_cases hD : (k = j.castSucc ∧ b = j.castSucc) ∨ (k = j.succ ∧ b = j.succ)
    · have h1 : (simpleSwap j b < k ↔ ¬ b < simpleSwap j k) := by
        constructor
        · intro h h'; exact (hiff.mp ⟨fun _ => h', fun _ => h⟩) hD
        · intro h
          by_contra h'
          exact (hiff.mp ⟨fun h'' => absurd h'' h', fun h'' => absurd h'' h⟩) hD
      by_cases hX : σ (simpleSwap j k) < σ b
      · by_cases hb : b < simpleSwap j k
        · simp [hD, hX, hb, h1.not.mpr (not_not.mpr hb)]
        · simp [hD, hX, hb, h1.mpr hb]
      · simp [hD, hX]
    · have h1 := hiff.mpr hD
      by_cases hX : σ (simpleSwap j k) < σ b
      · by_cases hb : b < simpleSwap j k <;> simp [hD, hX, hb, h1]
      · simp [hD, hX]
  rw [hre, prod_congr rfl (fun b _ => key b), prod_mul_distrib, ← colSign]
  congr 1
  by_cases h₁ : k = j.castSucc
  · subst h₁
    rw [ite_eq_left rfl, Fintype.prod_eq_single j.castSucc]
    · simp [simpleSwap_castSucc]
    · intro b hb
      simp [hb, castSucc_ne_succ]
  · rw [ite_eq_right h₁]
    by_cases h₂ : k = j.succ
    · subst h₂
      rw [ite_eq_left rfl, Fintype.prod_eq_single j.succ]
      · simp [simpleSwap_succ]
      · intro b hb
        simp [hb, (castSucc_ne_succ j).symm]
    · rw [ite_eq_right h₂]
      refine prod_eq_one fun b _ => ?_
      simp [h₁, h₂]

/-- The column signs of a simple reflection: `-1` in the second column `i + 1` of its pair and
`1` in every other column (in characteristic two these values coincide). -/
theorem colSign_simpleSwap (i : Fin m) (k : Fin (m + 1)) :
    colSign (F := F) (simpleSwap i) k = if k = i.succ then -1 else 1 := by
  have h := colSign_simpleSwap_mul (F := F) i 1 k
  rw [mul_one, colSign_one, one_mul] at h
  rw [h]
  have h1s : (1 : Perm (Fin (m + 1))).symm = 1 := rfl
  simp only [Perm.one_apply, h1s]
  by_cases h₁ : k = i.succ
  · simp [h₁]
  · by_cases h₂ : k = i.castSucc
    · subst h₂
      simp [castSucc_ne_succ, (Fin.castSucc_lt_succ (i := i)).not_gt]
    · simp [h₁, h₂]

/-- Adjacent columns whose images are adjacent: the sign of column `j + 1` is the sign of
column `j` multiplied by `-1` if `σ` reverses the order of the pair and by `1` if it preserves
it. -/
theorem colSign_succ_of_adjacent (σ : Perm (Fin (m + 1))) (j : Fin m)
    (hadj : (σ j.castSucc : ℕ) = σ j.succ + 1 ∨ (σ j.succ : ℕ) = σ j.castSucc + 1) :
    colSign (F := F) σ j.succ =
      colSign σ j.castSucc * (if σ j.succ < σ j.castSucc then -1 else 1) := by
  have key : ∀ a, (if a < j.succ ∧ σ j.succ < σ a then (-1 : Fˣ) else 1) =
      (if a < j.castSucc ∧ σ j.castSucc < σ a then -1 else 1) *
      (if a = j.castSucc ∧ σ j.succ < σ j.castSucc then -1 else 1) := by
    intro a
    by_cases ha : a = j.castSucc
    · subst ha
      by_cases hlt : σ j.succ < σ j.castSucc <;> simp [hlt]
    · have hne₁ : σ a ≠ σ j.castSucc := σ.injective.ne ha
      by_cases hlt : a < j.castSucc
      · have hne₂ : σ a ≠ σ j.succ := σ.injective.ne
          (ne_of_lt (hlt.trans (Fin.castSucc_lt_succ (i := j))))
        have hlt' : a < j.succ := hlt.trans (Fin.castSucc_lt_succ (i := j))
        have hiff : σ j.succ < σ a ↔ σ j.castSucc < σ a := by
          have h₁ : (σ a : ℕ) ≠ σ j.castSucc := fun h => hne₁ (Fin.ext h)
          have h₂ : (σ a : ℕ) ≠ σ j.succ := fun h => hne₂ (Fin.ext h)
          simp only [Fin.lt_def]
          omega
        simp [ha, hlt, hlt', hiff]
      · have hlt' : ¬ a < j.succ := by
          intro h
          apply hlt
          have h₁ : (a : ℕ) < j + 1 := by simpa [Fin.lt_def] using h
          have h₂ : (a : ℕ) ≠ j := fun h => ha (Fin.ext (by simpa using h))
          rw [Fin.lt_def, Fin.val_castSucc]
          omega
        simp [ha, hlt, hlt']
  rw [colSign, prod_congr rfl (fun a _ => key a), prod_mul_distrib, ← colSign]
  congr 1
  rw [Fintype.prod_eq_single j.castSucc]
  · simp
  · intro a ha
    simp [ha]

end Langlands.KazhdanPatterson.Matsumoto
