import Langlands.Endoscopy.Classical.TitsBlocks
import Langlands.Endoscopy.Classical.TitsMatrixProof

/-! # Column signs in the Levi blocks of split symplectic and odd orthogonal groups -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.BC

open EvenOrthogonal (Cuts)

variable {n : ℕ} {a : Signed n} {i j : Fin n}

/-- Adjacent unflipped axes with consecutive increasing images have the same
crossing set. -/
theorem crossings_straight_step (h : i.val + 1 = j.val)
    (hp : (a.perm i).val + 1 = (a.perm j).val)
    (hi : a.flip i = false) (hj : a.flip j = false) :
    crossings a i = crossings a j := by
  unfold crossings
  congr 1
  ext x
  by_cases hxi : x = i
  · subst x
    simp [hi, hj, show ¬j < i by omega]
  by_cases hxj : x = j
  · subst x
    simp [hi, hj, show ¬ a.perm j < a.perm i by omega, show ¬j < i by omega]
  have hx := a.perm.injective.ne hxi
  simp only [Finset.mem_filter, hi, hj, show i < x ↔ j < x by omega,
    show x < i ↔ x < j by omega, show a.perm x < a.perm i ↔ a.perm x < a.perm j by omega]

/-- For adjacent flipped axes with consecutive decreasing images the first
crossing set contains exactly one extra axis, the second one. -/
theorem crossings_reversed_step (h : i.val + 1 = j.val)
    (hp : (a.perm j).val + 1 = (a.perm i).val)
    (hi : a.flip i = true) (hj : a.flip j = true) :
    crossings a i = crossings a j + 1 := by
  unfold crossings
  rw [← Finset.card_insert_of_notMem (a := j) (by simp)]
  congr 1
  ext x
  by_cases hxi : x = i
  · subst x
    simp [hi, hj, show ¬j < i by omega, show i ≠ j by omega, show ¬a.perm i < a.perm j by omega]
  by_cases hxj : x = j
  · subst x
    simp [hi, show i < j by omega]
  have hx := a.perm.injective.ne hxj
  simp only [Finset.mem_insert, hxj, false_or, Finset.mem_filter, hi, hj,
    show i < x ↔ j < x by omega, show x < i ↔ x < j by omega,
    show a.perm x < a.perm i ↔ a.perm x < a.perm j by omega]

/-- The crossings of an axis on the fixed terminal interval are exactly the
flipped axes. -/
theorem crossings_fixed_tail {m : ℕ}
    (h : ∀ x : Fin n, m ≤ x.val → a.perm x = x ∧ a.flip x = false) (hi : m ≤ i.val) :
    crossings a i = a.flips.card := by
  unfold crossings Signed.flips
  congr 1
  ext x
  obtain ⟨hip, hif⟩ := h i hi
  by_cases hx : m ≤ x.val
  · obtain ⟨hxp, hxf⟩ := h x hx
    simp [hif, hip, hxf, hxp]
    omega
  have hp : a.perm x < i := by
    by_contra! hle
    have he := a.perm.injective (h (a.perm x) (by omega)).1
    omega
  simp [hip, hif, hp, show x < i by omega, show ¬ i < x by omega]

private theorem constant_interval {l r : ℕ} (f : Fin n → ℕ)
    (step : ∀ x y : Fin n, l ≤ x.val → y.val < r → x.val + 1 = y.val → f x = f y)
    (hi : l ≤ i.val) (hi' : i.val < r) (hj : l ≤ j.val) (hj' : j.val < r) : f i = f j := by
  have cons (t : ℕ) (ht : l ≤ t) (ht' : t < r) (htn : t < n) :
      f ⟨t, htn⟩ = f ⟨l, by omega⟩ := by
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      exact (step ⟨t, by omega⟩ _ ht ht' rfl).symm.trans (ih (by omega) (by omega))
  exact (cons i.val hi hi' i.isLt).trans (cons j.val hj hj' j.isLt).symm

variable {c d : Cuts n} {B : BlockMap c d}

/-- On a block with nonzero sign, adding the source index makes the crossing
count constant. On the other blocks it is already constant. -/
theorem crossings_block (ha : B.Matches a) (k : d.ends)
    (hi : c.start (B.perm k) ≤ i.val) (hi' : i.val < (B.perm k).val)
    (hj : c.start (B.perm k) ≤ j.val) (hj' : j.val < (B.perm k).val) :
    crossings a i + (if B.sign k = 0 then 0 else i.val) =
    crossings a j + (if B.sign k = 0 then 0 else j.val) := by
  refine constant_interval (fun z => crossings a z + (if B.sign k = 0 then 0 else z.val))
    ?_ hi hi' hj hj'
  intro x y hx hy hxy
  obtain ⟨px, fx⟩ := ha k x hx (by omega)
  obtain ⟨py, fy⟩ := ha k y (by omega) hy
  by_cases h : B.sign k = 0
  · simp only [BlockMap.position, h, ↓reduceIte, ne_eq, not_true_eq_false,
      iff_false, Bool.not_eq_true] at px py fx fy ⊢
    rw [crossings_straight_step hxy (by omega) fx fy]
  · simp only [BlockMap.position, h, ↓reduceIte] at px py ⊢
    have hs := B.size k
    simp only [EvenOrthogonal.Cuts.width] at hs
    have he := crossings_reversed_step (a := a) hxy (by omega) (fx.mpr h) (fy.mpr h)
    omega

variable (k : Kind) (K : Type*) [Field K]

/-- All columns in the central interval have the same scalar. This includes
both members of every residual pair and the middle column in odd dimension. -/
theorem coeff_fixed_tail {m : ℕ}
    (h : ∀ x : Fin n, m ≤ x.val → a.perm x = x ∧ a.flip x = false)
    (z : Coord k n) (hl : m ≤ z.val) (hr : m ≤ z.rev.val) :
    coeff k K a z = (-1 : K) ^ a.flips.card := by
  have hs (x : Fin n) (hx : m ≤ x.val) : leading k K a x = (-1 : K) ^ a.flips.card := by
    simp [leading, (h x hx).2, crossings_fixed_tail h hx]
  unfold coeff
  split
  · exact hs _ hl
  split
  · rename_i hz
    dsimp only
    rw [hs ⟨_, hz⟩ hr, (h ⟨_, hz⟩ hr).2]
    simp [← inv_pow]
  · rfl

/-- The two halves of an unflipped block each have constant column coefficients. -/
theorem coeff_block_straight (hk : k ≠ .linear) (ha : B.Matches a) (t : d.ends)
    (ht : B.sign t = 0) (u v : Fin (d.width t))
    (hi : i.val = c.start (B.perm t) + u.val) (hj : j.val = c.start (B.perm t) + v.val) :
    coeff k K a (left k i) = coeff k K a (left k j) ∧
    coeff k K a (left k i).rev = coeff k K a (left k j).rev := by
  have hs := B.size t
  rw [EvenOrthogonal.Cuts.width] at hs
  have hci : i.val < (B.perm t).val := by omega
  have hcj : j.val < (B.perm t).val := by omega
  have he := crossings_block ha t (by omega) hci (by omega) hcj
  have fi := (ha t i (by omega) hci).2
  have fj := (ha t j (by omega) hcj).2
  simp only [ht, ↓reduceIte, add_zero, ne_eq, not_true_eq_false, iff_false,
    Bool.not_eq_true] at he fi fj
  simp [coeff_left, coeff_rev_left k K hk, leading, fi, fj, he]

/-- On a flipped block the coefficients alternate in the target index, both
for the original and for the paired columns. -/
theorem coeff_block_reversed (hk : k ≠ .linear) (ha : B.Matches a) (t : d.ends)
    (ht : B.sign t ≠ 0) (u v : Fin (d.width t))
    (hi : i.val = c.start (B.perm t) + u.rev.val) (hj : j.val = c.start (B.perm t) + v.rev.val) :
    coeff k K a (left k i) = (-1 : K) ^ u.val * (-1) ^ v.val * coeff k K a (left k j) ∧
    coeff k K a (left k i).rev = (-1 : K) ^ u.val * (-1) ^ v.val * coeff k K a (left k j).rev := by
  have hs := B.size t
  rw [EvenOrthogonal.Cuts.width] at hs
  have hci : i.val < (B.perm t).val := by omega
  have hcj : j.val < (B.perm t).val := by omega
  have he := crossings_block ha t (by omega) hci (by omega) hcj
  have fi := (ha t i (by omega) hci).2.mpr ht
  have fj := (ha t j (by omega) hcj).2.mpr ht
  simp only [ht, ↓reduceIte] at he
  rw [Fin.val_rev] at hi hj
  have hp : crossings a i + v.val = crossings a j + u.val := by omega
  have hsg : (-1 : K) ^ crossings a i = (-1 : K) ^ u.val * (-1) ^ v.val *
      (-1) ^ crossings a j := by
    have heq := congrArg (fun m => (-1 : K) ^ m) hp
    simp only [pow_add] at heq
    have hsq : (-1 : K) ^ v.val * (-1) ^ v.val = 1 := by rw [← mul_pow]; simp
    calc
      _ = (-1 : K) ^ crossings a i * (-1) ^ v.val * (-1) ^ v.val := by rw [mul_assoc, hsq, mul_one]
      _ = _ := by rw [heq]; ac_rfl
  have hl : leading k K a i = (-1 : K) ^ u.val * (-1) ^ v.val * leading k K a j := by
    unfold leading
    rw [fi, fj, hsg, mul_assoc]
  rw [coeff_left, coeff_left, coeff_rev_left k K hk, coeff_rev_left k K hk, hl, fi, fj]
  refine ⟨rfl, ?_⟩
  simp only [mul_inv_rev, ← inv_pow, inv_neg, inv_one]
  ac_rfl

end Langlands.Endoscopy.ClassicalTits.BC
