import Langlands.Endoscopy.Classical.TitsPinning
import Mathlib.Tactic.Ring
import Mathlib.Order.Fin.Basic

/-! # Reduced words and pinned matrices for signed permutations

The crossing counts in `leading` also measure word length. A right ascent
changes one crossing or adds one terminal flip, so it suffices to compute
the column operations of three elementary blocks. -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalTits
namespace Pinning
variable {n : ℕ} {k : Kind}

/-- Signed images ordered from the initial to the reflected side. -/
def code (w : Signed n) (x : Fin n) : ℕ :=
  if w.flip x then 2 * n - 1 - (w.perm x).val else (w.perm x).val

/-- Interchange the signed images of two source indices. -/
def adj (w : Signed n) (i j : Fin n) : Signed n :=
  ⟨(Equiv.swap i j).trans w.perm, fun x => w.flip (Equiv.swap i j x)⟩

/-- Change the sign attached to one source index. -/
def toggle (w : Signed n) (i : Fin n) : Signed n :=
  ⟨w.perm, fun x => if x = i then !w.flip x else w.flip x⟩

variable (w : Signed n) {i j : Fin n}

@[simp] theorem adj_adj (i j : Fin n) : adj (adj w i j) i j = w := by
  ext x <;> simp [adj]

@[simp] theorem toggle_toggle (i : Fin n) : toggle (toggle w i) i = w := by
  ext x <;> simp [toggle]; split <;> simp_all

@[simp] theorem code_adj (i j x : Fin n) : code (adj w i j) x = code w (Equiv.swap i j x) := by
  rfl

theorem code_ne (h : i ≠ j) : code w i ≠ code w j := by
  have := w.perm.injective.ne h
  unfold code
  split <;> split <;> omega

/-- The contribution of `y` to `crossings w x`. -/
def countPair (x y : Fin n) : ℕ :=
  if (x < y ∧ (w.flip x = true ∨ w.perm y < w.perm x)) ∨
     (y < x ∧ w.flip y = true ∧ w.perm y < w.perm x) then 1 else 0

theorem crossings_sum (x : Fin n) : crossings w x = ∑ y, countPair w x y := by
  rw [crossings, Finset.card_filter]; rfl

private theorem swap_lt (h : i.val + 1 = j.val) (x y : Fin n)
    (h₁ : ¬ (x = i ∧ y = j)) (h₂ : ¬ (x = j ∧ y = i)) :
    Equiv.swap i j x < Equiv.swap i j y ↔ x < y := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

set_option maxHeartbeats 600000 in
private theorem pair_adj (h : i.val + 1 = j.val) (ha : code w i < code w j) (x y : Fin n) :
    countPair (adj w i j) x y = countPair w (Equiv.swap i j x) (Equiv.swap i j y) +
      if x = i ∧ y = j then 1 else 0 := by
  have hij : i < j := by omega
  have hp := w.perm.injective.ne hij.ne
  unfold code at ha
  by_cases h₁ : x = i ∧ y = j
  · obtain ⟨rfl, rfl⟩ := h₁
    simp only [countPair, adj, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      hij, not_lt_of_ge hij.le, true_and, false_and, false_or, or_false, and_true, ↓reduceIte]
    cases hx : w.flip x <;> cases hy : w.flip y <;> simp [hx, hy] at ha ⊢ <;> omega
  rw [ite_eq_right h₁, add_zero]
  by_cases h₂ : x = j ∧ y = i
  · obtain ⟨rfl, rfl⟩ := h₂
    simp only [countPair, adj, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      hij, not_lt_of_ge hij.le, true_and, false_and, false_or, or_false]
    cases hx : w.flip x <;> cases hy : w.flip y <;> simp [hx, hy] at ha ⊢ <;> omega
  simp only [countPair, adj, Equiv.trans_apply, swap_lt h x y h₁ h₂,
    swap_lt h y x (mt And.symm h₂) (mt And.symm h₁)]
  rfl

/-- Reindexing by the swap accounts for every crossing except the new one
at the first of the two source indices. -/
theorem crossings_adj (h : i.val + 1 = j.val) (ha : code w i < code w j) (x : Fin n) :
    crossings (adj w i j) x = crossings w (Equiv.swap i j x) + if x = i then 1 else 0 := by
  rw [crossings_sum, crossings_sum]
  simp_rw [pair_adj w h ha]
  rw [Finset.sum_add_distrib, Equiv.sum_comp (Equiv.swap i j)]
  by_cases hx : x = i <;> simp [hx]

theorem crossings_toggle (hi : i.val + 1 = n) (x : Fin n) :
    crossings (toggle w i) x = crossings w x := by
  rw [crossings_sum, crossings_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [countPair, toggle]
  have h₁ : ¬ i < y := by omega
  have h₂ : ¬ i < x := by omega
  by_cases hx : x = i <;> by_cases hy : y = i <;> simp [hx, hy, h₁, h₂]

theorem flips_adj (i j : Fin n) : (adj w i j).flips.card = w.flips.card := by
  unfold Signed.flips
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp (Equiv.swap i j) (fun x => if w.flip x then 1 else 0)

theorem flips_toggle (hf : w.flip i = false) : (toggle w i).flips.card = w.flips.card + 1 := by
  have ht : (toggle w i).flips = insert i w.flips := by
    ext x
    by_cases hx : x = i <;> simp [Signed.flips, toggle, hx, hf]
  rw [ht, Finset.card_insert_of_notMem (by simp [Signed.flips, hf])]

theorem parity_toggle (i : Fin n) : (toggle w i).flips.card % 2 = 1 - w.flips.card % 2 := by
  cases hf : w.flip i with
  | false => rw [flips_toggle w hf]; omega
  | true =>
    have := flips_toggle (toggle w i) (i := i) (by simp [toggle, hf])
    rw [toggle_toggle] at this
    omega

theorem comp_adj (h : i.val + 1 = j.val) :
    w.comp (Simple.adjacent (k := k) i j h).reflection = adj w i j := by
  ext x <;> simp [Simple.reflection, Signed.comp, adj]

theorem comp_terminal (hi : i.val + 1 = n) (hk : k = .odd ∨ k = .symplectic) :
    w.comp (Simple.terminal i hi hk).reflection = toggle w i := by
  ext x <;> simp [Simple.reflection, Signed.comp, toggle]
  by_cases hx : x = i <;> simp [hx]

theorem comp_last (hi : i.val + 1 = n) : w.comp (swapLast n) = toggle w i := by
  ext x <;> simp [swapLast, Signed.comp, toggle]
  have hx : x.val + 1 = n ↔ x = i := by omega
  by_cases h : x = i <;> simp [hx, h, hi]

theorem comp_fork (h : i.val + 1 = j.val) (hj : j.val + 1 = n) (hk : k = .even) :
    w.comp (Simple.fork i j h hj hk).reflection = toggle (adj (toggle w j) i j) j := by
  have hne : i ≠ j := by omega
  ext x <;> simp [Simple.reflection, Signed.comp, toggle, adj]
  by_cases hx : x = i
  · simp [hx, hne]
  by_cases hy : x = j
  · simp [hy, hne]
  simp [Equiv.swap_apply_def, hx, hy]

theorem twice (s : Simple k n) : (w.comp s.reflection).comp s.reflection = w := by
  cases s <;> simp only [comp_adj, comp_terminal, comp_fork, toggle_toggle, adj_adj]

/-- The right ascent tests, using the last sign change to turn the fork
into an adjacent swap. -/
def ascent : Simple k n → Prop
  | .adjacent i j _ => code w i < code w j
  | .terminal i _ _ => w.flip i = false
  | .fork i j _ _ _ => code (toggle w j) i < code (toggle w j) j

theorem reverse_ascent (s : Simple k n) (h : ¬ ascent w s) : ascent (w.comp s.reflection) s := by
  cases s with
  | adjacent i j hij =>
    simp only [ascent, comp_adj, code_adj, Equiv.swap_apply_left, Equiv.swap_apply_right] at *
    exact lt_of_le_of_ne (le_of_not_gt h) (code_ne w (by omega))
  | terminal i hi hk => simp [ascent, comp_terminal, toggle] at *; exact h
  | fork i j hij hj hk =>
    simp only [ascent, comp_fork, toggle_toggle, code_adj, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at *
    exact lt_of_le_of_ne (le_of_not_gt h) (code_ne (toggle w j) (by omega))

/-- Crossing statistic with the terminal contribution in types B and C.
In type A validity forces the flip count to vanish. -/
def len (k : Kind) : ℕ :=
  (∑ x, crossings w x) + if k = .even then 0 else w.flips.card

theorem len_adj (h : i.val + 1 = j.val) (ha : code w i < code w j) :
    len (adj w i j) k = len w k + 1 := by
  unfold len
  simp_rw [crossings_adj w h ha]
  rw [Finset.sum_add_distrib, Equiv.sum_comp (Equiv.swap i j), flips_adj]
  simp [add_right_comm]

theorem len_even (hi : i.val + 1 = n) : len (toggle w i) .even = len w .even := by
  simp [len, crossings_toggle w hi]

theorem len_ascent (s : Simple k n) (ha : ascent w s) :
    len (w.comp s.reflection) k = len w k + 1 := by
  cases s with
  | adjacent i j h => rw [comp_adj, len_adj w h ha]
  | terminal i hi hk =>
    rw [comp_terminal]
    have hne : k ≠ .even := by rcases hk with rfl | rfl <;> decide
    simp [len, crossings_toggle w hi, flips_toggle w (i := i) ha, hne, add_assoc]
  | fork i j h hj hk =>
    subst k
    rw [comp_fork, len_even _ hj, len_adj _ h ha, len_even _ hj]

/-- Valid signed actions in the connected group. -/
def good (k : Kind) : Prop := w.valid k ∧ (k = .even → w.flips.card % 2 = 0)

theorem good_step (hw : good w k) (s : Simple k n) : good (w.comp s.reflection) k := by
  cases s with
  | adjacent i j h =>
    rw [comp_adj]
    exact ⟨fun hk x => hw.1 hk (Equiv.swap i j x), fun hk => by rw [flips_adj]; exact hw.2 hk⟩
  | terminal i hi hk =>
    rcases hk with rfl | rfl <;> simp [good, Signed.valid]
  | fork i j hij hj hk =>
    subst k
    rw [comp_fork]
    refine ⟨by simp [Signed.valid], fun _ => ?_⟩
    rw [parity_toggle, flips_adj, parity_toggle, hw.2 rfl]

theorem good_connected (hw : w.valid k) : good (connectedPart k w) k := by
  unfold connectedPart
  split
  next h =>
    obtain ⟨rfl, hp⟩ := h
    cases n with
    | zero => simp [Signed.flips] at hp
    | succ n =>
      rw [comp_last w (i := Fin.last n) rfl]
      exact ⟨by simp [Signed.valid], fun _ => by rw [parity_toggle, hp]⟩
  next h =>
    refine ⟨hw, fun hk => ?_⟩
    have hn : w.flips.card % 2 ≠ 1 := fun h1 => h ⟨hk, h1⟩
    omega

theorem increasing (ha : ∀ s : Simple k n, ascent w s) : StrictMono (code w) := by
  cases n with
  | zero => intro a; exact Fin.elim0 a
  | succ m => exact Fin.strictMono_iff_lt_succ.mpr fun i => ha (.adjacent i.castSucc i.succ rfl)

/-- Flipped indices form a final segment under the adjacent ascent tests.
In type D the fork bounds its size by one, and parity excludes one. -/
theorem no_flips (hw : good w k) (ha : ∀ s : Simple k n, ascent w s) :
    ∀ x, w.flip x = false := by
  have hm := increasing w ha
  have up : ∀ x y, x ≤ y → w.flip x = true → w.flip y = true := by
    intro x y hxy hx
    have h := hm.monotone hxy
    cases hy : w.flip y <;> simp [code, hx, hy] at h ⊢; omega
  cases n with
  | zero => exact fun x => Fin.elim0 x
  | succ m =>
    let z := Fin.last m
    have hz : z.val = m := rfl
    intro x
    by_contra hf
    have hfz := up x z (by omega) (by simpa using hf)
    cases k with
    | linear => exact Bool.noConfusion ((hw.1 rfl z).symm.trans hfz)
    | odd =>
      have he : w.flip z = false := ha (.terminal z rfl (.inl rfl))
      simp [he] at hfz
    | symplectic =>
      have he : w.flip z = false := ha (.terminal z rfl (.inr rfl))
      simp [he] at hfz
    | even =>
      have hs : w.flips = {z} := by
        ext y
        simp only [Signed.flips, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun hy => ?_, fun e => e.symm ▸ hfz⟩
        by_contra ne
        let t : Fin (m + 1) := ⟨m - 1, by omega⟩
        have ht : t.val = m - 1 := rfl
        have hft := up y t (by omega) hy
        have h : code (toggle w z) t < code (toggle w z) z := ha (.fork t z (by omega) rfl rfl)
        simp [code, toggle, show t ≠ z by omega, hft, hfz] at h
        omega
      have := hw.2 rfl
      simp [hs] at this

theorem sorted (hw : good w k) (ha : ∀ s : Simple k n, ascent w s) : w = Signed.identity n := by
  have hf := no_flips w hw ha
  have hm : StrictMono w.perm := by
    intro x y hxy
    have := increasing w ha hxy
    simpa [code, hf] using this
  have hi : StrictMono w.perm.symm := by
    intro x y hxy
    rw [← hm.lt_iff_lt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hxy
  ext x
  · exact le_antisymm (by simpa [Signed.identity] using hi.id_le (w.perm x)) (hm.id_le x)
  · exact hf x

theorem word_append (L : List (Simple k n)) (s : Simple k n) :
    word (L ++ [s]) = (word L).comp s.reflection := by
  induction L with
  | nil => ext x <;> simp [word, Signed.comp, Signed.identity]
  | cons t L ih =>
    change t.reflection.comp (word (L ++ [s])) = (t.reflection.comp (word L)).comp s.reflection
    rw [ih]
    ext x <;> simp [Signed.comp]

@[simp] theorem crossings_id (x : Fin n) : crossings (Signed.identity n) x = 0 := by
  rw [crossings_sum]
  exact Finset.sum_eq_zero fun y _ => by simp [countPair, Signed.identity]; omega

@[simp] theorem len_id : len (Signed.identity n) k = 0 := by
  simp only [len, crossings_id, Finset.sum_const_zero, zero_add]; simp [Signed.flips, Signed.identity]

theorem len_le (L : List (Simple k n)) : len (word L) k ≤ L.length := by
  induction L using List.reverseRecOn with
  | nil => exact (len_id (n := n) (k := k)).le
  | append_singleton L s ih =>
    rw [word_append, List.length_append, List.length_singleton]
    by_cases h : ascent (word L) s
    · rw [len_ascent _ s h]; omega
    have hd := len_ascent _ s (reverse_ascent _ s h)
    rw [twice] at hd
    omega

/-- Reversing a descent realizes the lower bound from `len_le`. -/
theorem shortest (hw : good w k) : ∃ L : List (Simple k n), word L = w ∧ L.length = len w k := by
  induction h : len w k using Nat.strong_induction_on generalizing w with
  | h l ih =>
    by_cases ha : ∀ s : Simple k n, ascent w s
    · rw [sorted w hw ha, len_id] at h
      exact ⟨[], (sorted w hw ha).symm, h⟩
    push Not at ha
    obtain ⟨s, hs⟩ := ha
    have hd := len_ascent _ s (reverse_ascent _ s hs)
    rw [twice] at hd
    obtain ⟨L, hL, hl⟩ := ih (len (w.comp s.reflection) k) (by omega) _ (good_step w hw s) rfl
    exact ⟨L ++ [s], by rw [word_append, hL, twice], by rw [List.length_append, hl, ← h, hd]; rfl⟩

/-! ## Elementary pinned blocks acting on columns of an arbitrary matrix -/

section Blocks
variable {K : Type*} [Field K]
variable (M : Square k n K) (r x a b c d : Coord k n)

private theorem mul_exp_apply (X : Square k n K) :
    (M * expTwo K X) r x = M r x + (M * X) r x + (2 : K)⁻¹ * (M * X * X) r x := by
  simp only [expTwo, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private theorem mul_unit_apply :
    (M * Matrix.single a b (1 : K)) r x = if x = b then M r a else 0 := by
  by_cases hx : x = b <;> simp [hx]

private theorem block_one (hab : a ≠ b) :
    let X : Square k n K := Matrix.single a b 1
    (M * (expTwo K X * expTwo K (-X.transpose) * expTwo K X)) r x =
      if x = a then -M r b else if x = b then M r a else M r x := by
  dsimp only
  simp only [Matrix.transpose_single, ← Matrix.mul_assoc, mul_exp_apply, Matrix.mul_neg,
    Matrix.neg_apply, mul_unit_apply, hab, hab.symm, ↓reduceIte, mul_zero, add_zero, neg_zero]
  by_cases hx : x = a
  · simp [hx, hab]
  by_cases hy : x = b <;> simp [hx, hy, hab.symm]

set_option maxHeartbeats 800000 in
private theorem block_two (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let X : Square k n K := Matrix.single a b 1 - Matrix.single c d 1
    (M * (expTwo K X * expTwo K (-X.transpose) * expTwo K X)) r x =
      if x = a then -M r b else if x = b then M r a else
      if x = c then M r d else if x = d then -M r c else M r x := by
  dsimp only
  simp only [Matrix.transpose_sub, Matrix.transpose_single, ← Matrix.mul_assoc, mul_exp_apply,
    Matrix.mul_neg, Matrix.neg_apply, Matrix.mul_sub, Matrix.sub_apply, mul_unit_apply,
    hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm,
    ↓reduceIte, mul_zero, add_zero, sub_zero, zero_sub, neg_zero]
  by_cases h₁ : x = a
  · simp [h₁, hab, hac, had]
  by_cases h₂ : x = b
  · simp [h₂, hab.symm, hbc, hbd]
  by_cases h₃ : x = c
  · simp [h₃, hac.symm, hbc.symm, hcd]
  by_cases h₄ : x = d
  · simp [h₄, had.symm, hbd.symm, hcd.symm]
  simp [h₁, h₂, h₃, h₄]

set_option maxHeartbeats 1000000 in
private theorem block_short [CharZero K] (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) :
    let X : Square k n K := Matrix.single a c 1 - Matrix.single c d 1
    (M * (expTwo K X * expTwo K (-(2 : K) • X.transpose) * expTwo K X)) r x =
      if x = a then -2 * M r d else if x = c then -M r c else
      if x = d then -(2 : K)⁻¹ * M r a else M r x := by
  dsimp only
  simp only [Matrix.transpose_sub, Matrix.transpose_single, ← Matrix.mul_assoc, mul_exp_apply,
    Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_sub, Matrix.sub_apply, mul_unit_apply,
    hac, hac.symm, had, had.symm, hcd, hcd.symm, ↓reduceIte, mul_zero, add_zero, sub_zero,
    zero_sub]
  by_cases h₁ : x = a <;> by_cases h₂ : x = c <;> by_cases h₃ : x = d <;> simp_all <;> ring

end Blocks

/-! ## Applying the block formulas to the monomial matrices -/

section Columns
variable (K : Type*) [Field K]

@[local simp] theorem left_inj (x y : Fin n) : left k x = left k y ↔ x = y := by
  simp [left, Fin.ext_iff]

@[local simp] theorem rev_inj (x y : Fin n) : (left k x).rev = (left k y).rev ↔ x = y := by
  rw [Fin.rev_inj, left_inj]

theorem rev_ge (hk : k ≠ .linear) (x : Fin n) : n ≤ (left k x).rev.val := by
  cases k <;> simp_all [left, Kind.dim, Fin.val_rev] <;> omega

theorem left_ne_rev (hk : k ≠ .linear) (x y : Fin n) : left k x ≠ (left k y).rev := by
  have h : (left k x).val < n := x.isLt
  have := rev_ge hk y
  exact fun e => (not_lt.mpr this) (e ▸ h)

theorem rev_ne_left (hk : k ≠ .linear) (x y : Fin n) : (left k x).rev ≠ left k y :=
  (left_ne_rev hk y x).symm

/-- The zero-weight coordinate in the odd orthogonal model. -/
def mid (n : ℕ) : Coord .odd n := ⟨n, by simp [Kind.dim]; omega⟩

theorem mid_ne_left (x : Fin n) : mid n ≠ left .odd x := by
  simp [mid, left, Fin.ext_iff, ne_of_gt x.isLt]

theorem mid_ne_rev (x : Fin n) : mid n ≠ (left .odd x).rev := by
  intro e
  have eq := congrArg Fin.val e
  rw [Fin.val_rev] at eq
  simp [left, mid, Kind.dim] at eq; omega

theorem columns (x : Coord k n) :
    (∃ l, x = left k l) ∨ (k ≠ .linear ∧ ∃ l, x = (left k l).rev) ∨
      (k = .odd ∧ x.val = n) := by
  by_cases hx : x.val < n
  · exact .inl ⟨⟨x.val, hx⟩, rfl⟩
  have hk : k ≠ .linear := by
    intro h; subst k; exact hx x.isLt
  by_cases hy : x.rev.val < n
  · exact .inr (.inl ⟨hk, ⟨x.rev.val, hy⟩, (Fin.rev_rev x).symm⟩)
  right; right
  have := x.isLt
  rw [Fin.val_rev] at hy
  cases k <;> simp_all [Kind.dim] <;> omega

theorem matrix_left (r : Coord k n) (x : Fin n) :
    matrix k K w r (left k x) =
      if (if w.flip x then (left k (w.perm x)).rev else left k (w.perm x)) = r
      then leading k K w x else 0 := by
  simp [matrix, row, coeff, left]; rfl

theorem matrix_rev (hk : k ≠ .linear) (r : Coord k n) (x : Fin n) :
    matrix k K w r (left k x).rev =
      if (if w.flip x then left k (w.perm x) else (left k (w.perm x)).rev) = r
      then (if k = .symplectic ∧ w.flip x then -1 else 1) * (leading k K w x)⁻¹ else 0 := by
  simp only [matrix, row, coeff, not_lt.mpr (rev_ge hk x), ↓reduceDIte, Fin.rev_rev]
  simp only [left, Fin.isLt, ↓reduceDIte]; rfl

theorem matrix_mid (r : Coord .odd n) :
    matrix .odd K w r (mid n) = if mid n = r then (-1 : K) ^ w.flips.card else 0 := by
  have hm : (mid n).rev = mid n := by simp [mid, Fin.ext_iff, Fin.val_rev, Kind.dim]; omega
  have hn : ¬ (mid n).val < n := lt_irrefl n
  simp only [matrix, row, coeff, hm, hn, ↓reduceDIte]

theorem leading_adj (h : i.val + 1 = j.val) (ha : code w i < code w j) (x : Fin n) :
    leading k K (adj w i j) x =
      if x = i then -leading k K w j else leading k K w (Equiv.swap i j x) := by
  unfold leading
  rw [crossings_adj w h ha]
  by_cases hx : x = i <;> simp only [hx, adj, Equiv.swap_apply_left, ↓reduceIte, pow_succ,
    mul_neg, mul_one, neg_mul, add_zero]; rfl

theorem adj_left (h : i.val + 1 = j.val) (ha : code w i < code w j) (r : Coord k n) (x : Fin n) :
    matrix k K (adj w i j) r (left k x) =
      if x = i then -matrix k K w r (left k j) else matrix k K w r (left k (Equiv.swap i j x)) := by
  simp only [matrix_left, leading_adj w K h ha]
  by_cases hx : x = i
  · subst x; simp [adj]; split_ifs <;> simp
  · rw [ite_eq_right hx, ite_eq_right hx]; rfl

theorem adj_rev (hk : k ≠ .linear) (h : i.val + 1 = j.val) (ha : code w i < code w j)
    (r : Coord k n) (x : Fin n) :
    matrix k K (adj w i j) r (left k x).rev =
      if x = i then -matrix k K w r (left k j).rev else
      matrix k K w r (left k (Equiv.swap i j x)).rev := by
  simp only [matrix_rev _ K hk, leading_adj w K h ha]
  by_cases hx : x = i
  · subst x; simp [adj]; split_ifs <;> simp
  · rw [ite_eq_right hx, ite_eq_right hx]; rfl

theorem even_left (hi : i.val + 1 = n) (r : Coord .even n) (x : Fin n) :
    matrix .even K (toggle w i) r (left .even x) =
      if x = i then matrix .even K w r (left .even x).rev else matrix .even K w r (left .even x) := by
  simp only [matrix_left, matrix_rev _ K (by decide : Kind.even ≠ .linear), leading,
    crossings_toggle w hi]
  by_cases hx : x = i
  · subst x; cases hf : w.flip i <;> simp [toggle, ← inv_pow, hf]
  · simp [toggle, hx]

theorem even_rev (hi : i.val + 1 = n) (r : Coord .even n) (x : Fin n) :
    matrix .even K (toggle w i) r (left .even x).rev =
      if x = i then matrix .even K w r (left .even x) else matrix .even K w r (left .even x).rev := by
  simp only [matrix_left, matrix_rev _ K (by decide : Kind.even ≠ .linear), leading,
    crossings_toggle w hi]
  by_cases hx : x = i
  · subst x; cases hf : w.flip i <;> simp [toggle, ← inv_pow, hf]
  · simp [toggle, hx]

theorem matrix_id : matrix k K (Signed.identity n) = 1 := by
  ext r x
  simp only [Matrix.one_apply, eq_comm (a := r)]
  rcases columns x with ⟨l, rfl⟩ | ⟨hk, l, rfl⟩ | ⟨rfl, hx⟩
  · rw [matrix_left]
    simp only [leading, crossings_id]
    simp [Signed.identity]
  · rw [matrix_rev _ _ hk]
    simp only [leading, crossings_id]
    simp [Signed.identity]
  · have : x = mid n := Fin.ext hx
    rw [this, matrix_mid]
    simp [Signed.flips, Signed.identity]

theorem matrix_adj (h : i.val + 1 = j.val) (ha : code w i < code w j) :
    matrix k K (adj w i j) = matrix k K w * (Simple.adjacent (k := k) i j h).pinned K := by
  have hij : i ≠ j := by omega
  have hab : left k i ≠ left k j := by simp [hij]
  ext r x
  by_cases hk : k = .linear
  · subst k
    simp only [Simple.pinned, Simple.opposite, Simple.vector, ↓reduceIte, sub_zero]
    rw [block_one _ _ _ _ _ hab]
    rcases columns x with ⟨l, rfl⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
    · rw [adj_left w K h ha]
      by_cases hl : l = i
      · simp [hl]
      by_cases hl' : l = j <;> simp [hl, hl', Equiv.swap_apply_def, hij.symm]
    · exact (hn rfl).elim
    · cases hn
  simp only [Simple.pinned, Simple.opposite, Simple.vector, hk, ↓reduceIte]
  rw [block_two _ _ _ _ _ _ _ hab (left_ne_rev hk i j) (left_ne_rev hk i i)
    (left_ne_rev hk j j) (left_ne_rev hk j i) (by simp [hij.symm])]
  rcases columns x with ⟨l, rfl⟩ | ⟨_, l, rfl⟩ | ⟨rfl, hx⟩
  · rw [adj_left w K h ha]
    by_cases hl : l = i
    · simp [hl]
    by_cases hl' : l = j <;> simp [hl, hl', Equiv.swap_apply_def, hij.symm, left_ne_rev hk]
  · rw [adj_rev w K hk h ha]
    by_cases hl : l = i
    · simp [hl, hij, rev_ne_left hk]
    by_cases hl' : l = j <;> simp [hl, hl', Equiv.swap_apply_def, hij.symm, rev_ne_left hk]
  · have : x = mid n := Fin.ext hx
    simp [this, mid_ne_left, mid_ne_rev, matrix_mid, flips_adj]

theorem matrix_fork (h : i.val + 1 = j.val) (hj : j.val + 1 = n)
    (ha : code (toggle w j) i < code (toggle w j) j) :
    matrix .even K (toggle (adj (toggle w j) i j) j) =
      matrix .even K w * (Simple.fork i j h hj rfl).pinned K := by
  have hk : Kind.even ≠ .linear := by decide
  have hij : i ≠ j := by omega
  ext r x
  simp only [Simple.pinned, Simple.opposite, Simple.vector]
  rw [block_two _ _ _ _ _ _ _ (left_ne_rev hk i j) (by simp [hij]) (left_ne_rev hk i i)
    (rev_ne_left hk j j) (by simp [hij.symm]) (left_ne_rev hk j i)]
  rcases columns x with ⟨l, rfl⟩ | ⟨_, l, rfl⟩ | ⟨hn, _⟩
  · simp only [even_left _ K hj, adj_left _ K h ha, adj_rev _ K hk h ha, even_rev _ K hj,
      left_ne_rev hk, left_inj, ↓reduceIte]
    by_cases hl : l = i
    · simp [hl, hij]
    by_cases hl' : l = j <;> simp [hl, hl', Equiv.swap_apply_def, hij, hij.symm]
  · simp only [even_rev _ K hj, adj_left _ K h ha, adj_rev _ K hk h ha, even_left _ K hj,
      rev_ne_left hk, rev_inj, ↓reduceIte]
    by_cases hl : l = i
    · simp [hl, hij]
    by_cases hl' : l = j <;> simp [hl, hl', Equiv.swap_apply_def, hij, hij.symm]
  · cases hn

theorem matrix_symplectic (hi : i.val + 1 = n) (ha : w.flip i = false) :
    matrix .symplectic K (toggle w i) = matrix .symplectic K w *
      (Simple.terminal (k := .symplectic) i hi (.inr rfl)).pinned K := by
  have hk : Kind.symplectic ≠ .linear := by decide
  ext r x
  simp only [Simple.pinned, Simple.opposite, Simple.vector, reduceCtorEq, ↓reduceDIte, ↓reduceIte]
  rw [block_one _ _ _ _ _ (left_ne_rev hk i i)]
  rcases columns x with ⟨l, rfl⟩ | ⟨_, l, rfl⟩ | ⟨hn, _⟩
  · by_cases hl : l = i
    · subst l
      simp only [↓reduceIte, matrix_left, matrix_rev _ K hk, leading, crossings_toggle w hi]
      simp [toggle, ha, ← inv_pow]; split <;> simp
    simp only [left_inj, hl, left_ne_rev hk, ↓reduceIte, matrix_left, leading, crossings_toggle w hi]
    simp [toggle, hl]
  · by_cases hl : l = i
    · subst l
      simp only [rev_ne_left hk, ↓reduceIte, matrix_left, matrix_rev _ K hk, leading, crossings_toggle w hi]
      simp [toggle, ha, ← inv_pow]
    simp only [rev_inj, hl, rev_ne_left hk, ↓reduceIte, matrix_rev _ K hk, leading, crossings_toggle w hi]
    simp [toggle, hl]
  · cases hn

theorem matrix_odd [CharZero K] (hi : i.val + 1 = n) (ha : w.flip i = false) :
    matrix .odd K (toggle w i) = matrix .odd K w *
      (Simple.terminal (k := .odd) i hi (.inl rfl)).pinned K := by
  have hk : Kind.odd ≠ .linear := by decide
  ext r x
  let X : Square .odd n K := Matrix.single (left .odd i) (mid n) 1 -
    Matrix.single (mid n) (left .odd i).rev 1
  change _ = (matrix .odd K w * (expTwo K X * expTwo K (-((2 : K) • X.transpose)) * expTwo K X)) r x
  rw [← neg_smul]
  rw [block_short _ _ _ _ _ _ (mid_ne_left i).symm (left_ne_rev hk i i) (mid_ne_rev i)]
  rcases columns x with ⟨l, rfl⟩ | ⟨_, l, rfl⟩ | ⟨_, hx⟩
  · by_cases hl : l = i
    · subst l
      simp only [↓reduceIte, matrix_left, matrix_rev _ K hk, leading, crossings_toggle w hi]
      simp [toggle, ha, ← inv_pow]; split <;> ring
    simp only [left_inj, hl, left_ne_rev hk, (mid_ne_left l).symm, ↓reduceIte, matrix_left,
      leading, crossings_toggle w hi]
    simp [toggle, hl]
  · by_cases hl : l = i
    · subst l
      simp only [rev_ne_left hk, (mid_ne_rev i).symm, ↓reduceIte, matrix_left, matrix_rev _ K hk,
        leading, crossings_toggle w hi]
      simp [toggle, ha, ← inv_pow, mul_inv_rev]
    simp only [rev_inj, hl, rev_ne_left hk, (mid_ne_rev l).symm, ↓reduceIte, matrix_rev _ K hk,
      leading, crossings_toggle w hi]
    simp [toggle, hl]
  · have : x = mid n := Fin.ext hx
    simp [this, mid_ne_left, matrix_mid, flips_toggle w ha, pow_succ]; split <;> simp

/-- Multiplicativity for a right ascent, including the actual column scalars. -/
theorem matrix_step [CharZero K] (s : Simple k n) (ha : ascent w s) :
    matrix k K (w.comp s.reflection) = matrix k K w * s.pinned K := by
  cases s with
  | adjacent i j h => rw [comp_adj]; exact matrix_adj w K h ha
  | terminal i hi hk =>
    rw [comp_terminal]
    rcases hk with rfl | rfl
    · exact matrix_odd w K hi ha
    · exact matrix_symplectic w K hi ha
  | fork i j h hj hk => subst k; rw [comp_fork]; exact matrix_fork w K h hj ha

theorem matrix_word [CharZero K] (L : List (Simple k n)) (hl : L.length = len (word L) k) :
    matrix k K (word L) = (L.map (Simple.pinned K)).prod := by
  induction L using List.reverseRecOn with
  | nil => exact matrix_id K
  | append_singleton L s ih =>
    rw [word_append, List.length_append, List.length_singleton] at hl
    have hle := len_le L
    have ha : ascent (word L) s := by
      by_contra hn
      have hd := len_ascent _ s (reverse_ascent _ s hn)
      rw [twice] at hd
      omega
    rw [len_ascent _ s ha] at hl
    rw [word_append, matrix_step _ K s ha, ih (by omega)]
    simp

private theorem mul_component (h : outside .even w) (M : Square .even n K) (r x : Coord .even n) :
    (M * componentMatrix K .even w) r x =
      M r (if x.val + 1 = n ∨ x.val = n then x.rev else x) := by
  rw [Matrix.mul_apply]
  simp only [componentMatrix, h, ↓reduceIte, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ]

theorem matrix_component :
    matrix k K w = matrix k K (connectedPart k w) * componentMatrix K k w := by
  by_cases h : outside k w
  · obtain rfl := h.1
    cases n with
    | zero => simp [outside, Signed.flips] at h
    | succ m =>
      let z := Fin.last m
      have hz : z.val + 1 = m + 1 := rfl
      rw [connectedPart, ite_eq_left h, comp_last w hz]
      ext r x
      rw [mul_component w K h]
      rcases columns x with ⟨l, rfl⟩ | ⟨_, l, rfl⟩ | ⟨hn, _⟩
      · have he : (left .even l).val + 1 = m + 1 ∨ (left .even l).val = m + 1 ↔ l = z := by
          simp only [left]; omega
        simp only [he]
        by_cases hl : l = z <;> simp only [hl, ↓reduceIte, even_left w K hz, even_rev w K hz]
      · have he : (left .even l).rev.val + 1 = m + 1 ∨ (left .even l).rev.val = m + 1 ↔ l = z := by
          rw [Fin.val_rev]; simp only [Kind.dim, left]; omega
        simp only [he]
        by_cases hl : l = z <;> simp only [hl, ↓reduceIte, Fin.rev_rev, even_left w K hz, even_rev w K hz]
      · cases hn
  · simp [connectedPart, componentMatrix, h]

end Columns
end Pinning

open Pinning

/-- In each classical model the explicit monomial matrix is the product of
pinned simple representatives for any shortest word of the connected part,
followed by the specified component matrix. -/
theorem pinnedMatrix : PinnedMatrixStatement := by
  intro k n w hw
  obtain ⟨L, hL, hl⟩ := shortest _ (good_connected w hw)
  constructor
  · refine ⟨L, hL, fun L' hL' => ?_⟩
    rw [hl, ← hL']
    exact len_le L'
  intro K _ _ L' hred
  have he : L'.length = len (word L') k := by
    refine le_antisymm ?_ (len_le L')
    rw [hred.1, ← hl]
    exact hred.2 L hL
  rw [matrix_component w K, ← hred.1, matrix_word K L' he]

end Langlands.Endoscopy.ClassicalTits
