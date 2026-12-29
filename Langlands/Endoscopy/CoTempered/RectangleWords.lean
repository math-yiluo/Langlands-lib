import Langlands.Group.GL.InversionRoots
import Langlands.Representation.Classification.JuxtaposedShuffleCombinatorics
import Langlands.Representation.Classification.SegmentFullJacquetCentral

/-! # The two increasing-row readings of a rectangle -/

namespace Langlands.Endoscopy.CoTempered.MixedOperators.RectangleWords

open GeneralLinear

variable {a b d m : ℕ}

/-- The two increasing rows with starts `1,0`. Subtract `a/2` to center the word. -/
def rows (i : Fin (a + a)) : ℕ :=
  if i.val < a then i.val + 1 else i.val - a

/-- The `a` increasing pairs with starts `a-1,…,0`. -/
def columns (i : Fin (a + a)) : ℕ :=
  a - 1 - i.val / 2 + i.val % 2

theorem rows_reflect (i : Fin (a + a)) : rows i + rows i.rev = a := by
  unfold rows
  simp only [Fin.val_rev]
  split_ifs <;> omega

theorem rows_entry (j : Fin 2) (k : Fin a) :
    rows (a := a) ⟨k.val + a * j.val, by fin_cases j <;> simp; omega⟩ =
      j.rev.val + k.val := by
  fin_cases j <;> simp [rows]
  omega

theorem columns_entry (j : Fin a) (k : Fin 2) :
    columns (a := a) ⟨k.val + 2 * j.val, by omega⟩ = j.rev.val + k.val := by
  simp only [columns, Fin.val_rev]
  omega

/-- A permutation can be applied by adjacent exchanges whenever all its inverted
pairs have a forward gap of at least two in the original list. -/
private theorem reorder (x : Fin m → ℕ) (P : (Fin m → ℕ) → Prop) (h : P x)
    (hs : ∀ (y : Fin m → ℕ) (i j : Fin m), i.val + 1 = j.val →
      y i + 1 < y j → P y → P (y ∘ Equiv.swap i j))
    (σ : Equiv.Perm (Fin m))
    (hσ : ∀ i j, i < j → σ j < σ i → x (σ j) + 1 < x (σ i)) :
    P (x ∘ σ) := by
  by_cases he : σ = 1
  · subst σ
    exact h
  obtain ⟨k, hk, hd⟩ := SegmentFullJacquet.exists_descent_of_ne_one he
  let i : Fin m := ⟨k, by omega⟩
  let j : Fin m := ⟨k + 1, hk⟩
  have hij : i.val + 1 = j.val := rfl
  have hlt : i < j := by omega
  change σ j < σ i at hd
  have hstep : P (x ∘ (σ * Equiv.swap i j : Equiv.Perm (Fin m))) := by
    refine reorder x P h hs (σ * Equiv.swap i j) ?_
    intro s t hst hdesc
    change σ (Equiv.swap i j t) < σ (Equiv.swap i j s) at hdesc
    refine hσ _ _ ?_ hdesc
    refine (Classification.JuxtaposedShuffle.swap_lt_swap_iff hij.symm ?_ ?_).2 hst
    · rintro ⟨rfl, rfl⟩
      simp only [Equiv.swap_apply_right, Equiv.swap_apply_left] at hdesc
      exact (not_lt_of_ge hd.le) hdesc
    · rintro ⟨rfl, rfl⟩
      exact (not_lt_of_ge hlt.le) hst
  have hg : x ((σ * Equiv.swap i j) i) + 1 < x ((σ * Equiv.swap i j) j) := by
    simpa using hσ i j hlt hd
  have hh := hs _ i j hij hg hstep
  have heq : (x ∘ (σ * Equiv.swap i j : Equiv.Perm (Fin m))) ∘ Equiv.swap i j = x ∘ σ := by
    funext t
    simp
  exact heq ▸ hh
termination_by permutationInversionCount m σ
decreasing_by
  have hl : permutationInversionCount m (σ * Equiv.swap i j) + 1 =
      permutationInversionCount m σ :=
    permutationInversionCount_mul_simpleReflection hij hd
  exact Nat.lt_of_succ_le hl.le

/-- Read the two runs alternately, starting with the first run. -/
def interleave (a : ℕ) : Equiv.Perm (Fin (a + a)) where
  toFun i := ⟨if i.val % 2 = 0 then i.val / 2 else a + i.val / 2, by split <;> omega⟩
  invFun i := ⟨if i.val < a then 2 * i.val else 2 * (i.val - a) + 1, by split <;> omega⟩
  left_inv i := by apply Fin.ext; dsimp; split_ifs <;> omega
  right_inv i := by apply Fin.ext; dsimp; split_ifs <;> omega

theorem interleave_rows (i : Fin (a + a)) :
    rows (interleave a i).rev = columns i := by
  simp only [rows, columns, Fin.val_rev, interleave, Equiv.coe_fn_mk]
  split_ifs <;> omega

theorem reorder_reverse_rows (P : (Fin (a + a) → ℕ) → Prop)
    (h : P (fun i => rows i.rev))
    (hs : ∀ (y : Fin (a + a) → ℕ) (i j : Fin (a + a)), i.val + 1 = j.val →
      y i + 1 < y j → P y → P (y ∘ Equiv.swap i j)) :
    P columns := by
  have eq : (fun i : Fin (a + a) => rows i.rev) ∘ interleave a = columns :=
    funext interleave_rows
  rw [← eq]
  apply reorder _ _ h hs
  intro i j hij hji
  rw [interleave_rows, interleave_rows]
  simp only [Fin.lt_def, interleave, Equiv.coe_fn_mk] at hji
  unfold columns
  split_ifs at hji <;> omega

/-- A shuffle of rows of equal length, with no first entry placed earlier
than its prescribed position, is the concatenation of the rows. -/
theorem shuffle_forced (hd : 0 < d) (hm : b * d = m)
    (e : Fin b × Fin d ≃ Fin m)
    (hmono : ∀ j, StrictMono (fun i => e (j, i)))
    (hstart : ∀ j, d * j.val ≤ (e (j, ⟨0, hd⟩)).val) (j : Fin b) (i : Fin d) :
    (e (j, i)).val = i.val + d * j.val := by
  subst m
  have lower (r : Fin b) (k : ℕ) (hk : k < d) :
      k + d * r.val ≤ (e (r, ⟨k, hk⟩)).val := by
    induction k with
    | zero => simpa using hstart r
    | succ k ih =>
      have hk' : k < d := by omega
      have hlt := hmono r (show (⟨k, hk'⟩ : Fin d) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      have := ih hk'
      simp only [Fin.lt_def] at hlt
      omega
  let c : Fin b × Fin d ≃ Fin (b * d) := finProdFinEquiv
  have lo (q : Fin b × Fin d) : (c q).val ≤ (e q).val := lower q.1 q.2.val q.2.isLt
  have hs : ∑ q, (c q).val = ∑ q, (e q).val :=
    (c.sum_comp Fin.val).trans (e.sum_comp Fin.val).symm
  exact ((Finset.sum_eq_sum_iff_of_le (fun q _ => lo q)).1 hs (j, i)
    (Finset.mem_univ _)).symm

/-- For two rows, a match of the descending row heads alone forces the shuffle. -/
theorem rows_shuffle (ha : 0 < a) (e : Fin 2 × Fin a ≃ Fin (a + a))
    (hmono : ∀ j, StrictMono (fun i => e (j, i)))
    (hhead : ∀ j, rows (e (j, ⟨0, ha⟩)).rev + 1 = j.val + a)
    (j : Fin 2) (i : Fin a) :
    (e (j, i)).val = i.val + a * j.val := by
  refine shuffle_forced ha (two_mul a) e hmono ?_ j i
  intro k
  have fk := hhead k
  fin_cases k <;> simp [rows, Fin.val_rev] at fk ⊢
  split_ifs at fk <;> omega

/-- The analogous test for the transposed reading with rows of length two. -/
theorem columns_shuffle (e : Fin a × Fin 2 ≃ Fin (a + a))
    (hmono : ∀ j, StrictMono (fun i => e (j, i)))
    (hhead : ∀ j, columns (e (j, 0)).rev + 1 = j.val + 2)
    (j : Fin a) (i : Fin 2) :
    (e (j, i)).val = i.val + 2 * j.val := by
  refine shuffle_forced (by decide) (mul_two a) e hmono ?_ j i
  intro k
  have fk := hhead k
  simp only [columns, Fin.val_rev] at fk
  change 2 * k.val ≤ (e (k, 0)).val
  omega

end Langlands.Endoscopy.CoTempered.MixedOperators.RectangleWords
