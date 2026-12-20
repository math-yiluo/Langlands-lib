import Langlands.Endoscopy.Classical.TitsMatrix
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul

/-! # The product law for the classical Tits matrices -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits

universe u

open Finset

variable {n : ℕ}

/-! ### Signs indexed by parities -/

section Sign

variable (K : Type u) [Field K]

/-- The sign `(-1) ^ e` of a parity `e`. -/
def parSign (e : ZMod 2) : K := (-1 : K) ^ e.val

theorem parSign_add (a b : ZMod 2) : parSign K (a + b) = parSign K a * parSign K b := by
  unfold parSign
  rw [ZMod.val_add, ← pow_add, neg_one_pow_eq_pow_mod_two (R := K) (n := a.val + b.val)]

theorem neg_one_pow_eq_parSign (m : ℕ) : (-1 : K) ^ m = parSign K m := by
  unfold parSign
  rw [ZMod.val_natCast, neg_one_pow_eq_pow_mod_two]

theorem neg_one_zpow_eq_parSign (z : ℤ) : (-1 : K) ^ z = parSign K z := by
  rcases Int.even_or_odd z with h | h
  · rw [h.neg_one_zpow, (ZMod.intCast_eq_zero_iff_even).2 h]
    simp [parSign]
  · rw [h.neg_one_zpow, (ZMod.intCast_eq_one_iff_odd).2 h]
    simp [parSign, ZMod.val_one]

theorem parSign_mul_self (e : ZMod 2) : parSign K e * parSign K e = 1 := by
  unfold parSign
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem parSign_inv (e : ZMod 2) : (parSign K e)⁻¹ = parSign K e :=
  inv_eq_of_mul_eq_one_right (parSign_mul_self K e)

end Sign

/-! ### Monomial matrices -/

section Monomial

variable (k : Kind) (K : Type u) [Field K]

theorem matrix_mul_matrix_apply (a b : Signed n) (r c : Coord k n) :
    (matrix k K b * matrix k K a) r c =
      if row k b (row k a c) = r then coeff k K b (row k a c) * coeff k K a c else 0 := by
  simp only [Matrix.mul_apply, matrix]
  rw [Finset.sum_eq_single (row k a c)]
  · simp only [ite_true]
    split_ifs <;> simp
  · intro m _ hm
    simp [Ne.symm hm]
  · simp

end Monomial

/-! ### Rows of the initial, paired and middle columns -/

section Rows

variable (k : Kind)

theorem dim_linear : Kind.dim .linear n = n := rfl

theorem two_mul_le_dim (hk : k ≠ .linear) : 2 * n ≤ k.dim n := by
  cases k <;> simp_all [Kind.dim]

theorem rev_left_not_lt (hk : k ≠ .linear) (i : Fin n) : ¬ (left k i).rev.val < n := by
  have := two_mul_le_dim (n := n) k hk
  have hi := i.isLt
  simp only [Fin.val_rev, left]
  omega

theorem rev_rev_left_lt (i : Fin n) : (left k i).rev.rev.val < n := by
  simp [left]

theorem row_left (w : Signed n) (i : Fin n) :
    row k w (left k i) = if w.flip i then (left k (w.perm i)).rev else left k (w.perm i) := by
  unfold row
  rw [dite_eq_left (show (left k i).val < n from i.isLt)]
  rfl

theorem row_rev_left (hk : k ≠ .linear) (w : Signed n) (i : Fin n) :
    row k w (left k i).rev =
      if w.flip i then left k (w.perm i) else (left k (w.perm i)).rev := by
  unfold row
  rw [dite_eq_right (rev_left_not_lt k hk i), dite_eq_left (rev_rev_left_lt k i)]
  have : (⟨(left k i).rev.rev.val, rev_rev_left_lt k i⟩ : Fin n) = i := by
    ext; simp [left]
  simp only [this]

theorem row_middle (w : Signed n) (c : Coord k n) (h₁ : ¬ c.val < n) (h₂ : ¬ c.rev.val < n) :
    row k w c = c := by
  unfold row
  rw [dite_eq_right h₁, dite_eq_right h₂]

/-- Every column is initial, paired with an initial column, or the middle one. -/
theorem coord_cases (c : Coord k n) :
    (∃ i : Fin n, c = left k i) ∨ (k ≠ .linear ∧ ∃ i : Fin n, c = (left k i).rev) ∨
      (¬ c.val < n ∧ ¬ c.rev.val < n) := by
  by_cases h₁ : c.val < n
  · exact Or.inl ⟨⟨c.val, h₁⟩, rfl⟩
  by_cases h₂ : c.rev.val < n
  · refine Or.inr (Or.inl ⟨?_, ⟨c.rev.val, h₂⟩, ?_⟩)
    · rintro rfl
      exact h₁ c.isLt
    · ext
      simp [left, Fin.val_rev]
      omega
  · exact Or.inr (Or.inr ⟨h₁, h₂⟩)

variable {k}

theorem row_comp {a : Signed n} (b : Signed n) (ha : a.valid k) (c : Coord k n) :
    row k (b.comp a) c = row k b (row k a c) := by
  rcases coord_cases k c with ⟨i, rfl⟩ | ⟨hk, i, rfl⟩ | ⟨h₁, h₂⟩
  · by_cases hk : k = .linear
    · have hf := ha hk i
      simp [row_left, Signed.comp, hf]
    · cases hf : a.flip i <;> cases hg : b.flip (a.perm i) <;>
        simp [row_left, row_rev_left k hk, Signed.comp, hf, hg]
  · cases hf : a.flip i <;> cases hg : b.flip (a.perm i) <;>
      simp [row_left, row_rev_left k hk, Signed.comp, hf, hg]
  · rw [row_middle k _ c h₁ h₂, row_middle k _ c h₁ h₂, row_middle k _ c h₁ h₂]

end Rows

/-! ### Coefficients and exponents of the three kinds of columns -/

section Coeffs

variable (k : Kind) (K : Type u) [Field K]

theorem coeff_left (w : Signed n) (i : Fin n) : coeff k K w (left k i) = leading k K w i := by
  unfold coeff
  rw [dite_eq_left (show (left k i).val < n from i.isLt)]
  rfl

theorem coeff_rev_left (hk : k ≠ .linear) (w : Signed n) (i : Fin n) :
    coeff k K w (left k i).rev =
      (if k = .symplectic ∧ w.flip i then -1 else 1) * (leading k K w i)⁻¹ := by
  unfold coeff
  rw [dite_eq_right (rev_left_not_lt k hk i), dite_eq_left (rev_rev_left_lt k i)]
  have : (⟨(left k i).rev.rev.val, rev_rev_left_lt k i⟩ : Fin n) = i := by
    ext; simp [left]
  simp only [this]

theorem coeff_middle (w : Signed n) (c : Coord k n) (h₁ : ¬ c.val < n) (h₂ : ¬ c.rev.val < n) :
    coeff k K w c = (-1 : K) ^ w.flips.card := by
  unfold coeff
  rw [dite_eq_right h₁, dite_eq_right h₂]

theorem exponent_left (x : Lattice n) (i : Fin n) : exponent k x (left k i) = x i := by
  unfold exponent
  rw [dite_eq_left (show (left k i).val < n from i.isLt)]
  rfl

theorem exponent_rev_left (hk : k ≠ .linear) (x : Lattice n) (i : Fin n) :
    exponent k x (left k i).rev = -x i := by
  unfold exponent
  rw [dite_eq_right (rev_left_not_lt k hk i), dite_eq_left (rev_rev_left_lt k i)]
  have : (⟨(left k i).rev.rev.val, rev_rev_left_lt k i⟩ : Fin n) = i := by
    ext; simp [left]
  simp only [this]

theorem exponent_middle (x : Lattice n) (c : Coord k n) (h₁ : ¬ c.val < n)
    (h₂ : ¬ c.rev.val < n) : exponent k x c = 0 := by
  unfold exponent
  rw [dite_eq_right h₁, dite_eq_right h₂]

/-- The scalar that `leading` attaches to a flipped axis. -/
def flipScalar : K :=
  match k with
  | .odd => -2
  | .symplectic => -1
  | _ => 1

theorem leading_eq (w : Signed n) (i : Fin n) :
    leading k K w i =
      parSign K (crossings w i) * (if w.flip i then flipScalar k K else 1) := by
  unfold leading flipScalar
  rw [neg_one_pow_eq_parSign]
  cases k <;> rfl

theorem flipScalar_ne_zero [CharZero K] : flipScalar k K ≠ 0 := by
  cases k <;> norm_num [flipScalar]

end Coeffs

/-! ### Signed coordinate axes and positivity -/

section Axes

theorem axis_apply (i j : Fin n) : axis i j = if j = i then 1 else 0 := by
  simp [axis, Pi.single_apply]

/-- The vector `e_u`, or `-e_u` when `s` is set. -/
def sgnAxis (s : Bool) (u : Fin n) : Lattice n := if s then -axis u else axis u

theorem sgnAxis_apply (s : Bool) (u j : Fin n) :
    sgnAxis s u j = if j = u then (if s then -1 else 1) else 0 := by
  cases s <;> by_cases h : j = u <;> simp [sgnAxis, axis_apply, h]

theorem neg_sgnAxis (s : Bool) (u : Fin n) : -sgnAxis s u = sgnAxis (!s) u := by
  cases s <;> simp [sgnAxis]

theorem act_sgnAxis (w : Signed n) (s : Bool) (u : Fin n) :
    w.act (sgnAxis s u) = sgnAxis (s ^^ w.flip u) (w.perm u) := by
  ext j
  simp only [Signed.act, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sgnAxis_apply]
  by_cases h : j = w.perm u
  · subst h
    cases s <;> cases hf : w.flip u <;> simp [hf]
  · have : w.perm.symm j ≠ u := fun e => h (by rw [← e]; simp)
    simp [h, this]

theorem axis_eq_sgnAxis (u : Fin n) : axis u = sgnAxis false u := by
  simp [sgnAxis]

theorem axis_sub_axis (u v : Fin n) : axis u - axis v = sgnAxis false u + sgnAxis true v := by
  simp [sgnAxis, sub_eq_add_neg]

theorem axis_add_axis (u v : Fin n) : axis u + axis v = sgnAxis false u + sgnAxis false v := by
  simp [sgnAxis]

/-- Ordered pairs of distinct coordinates, the smaller first. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2

/-- The coroots `e_i - e_j` with `i < j`. -/
def diffs (n : ℕ) : Finset (Lattice n) := (pairs n).image fun p => axis p.1 - axis p.2

/-- The coroots `e_i + e_j` with `i < j`. -/
def sums (n : ℕ) : Finset (Lattice n) := (pairs n).image fun p => axis p.1 + axis p.2

theorem positive_linear : positive .linear n = diffs n := rfl

theorem positive_even : positive .even n = diffs n ∪ sums n := rfl

theorem positive_odd :
    positive .odd n = diffs n ∪ sums n ∪ Finset.univ.image (fun i : Fin n => axis i + axis i) :=
  rfl

theorem positive_symplectic :
    positive .symplectic n = diffs n ∪ sums n ∪ Finset.univ.image (axis (n := n)) :=
  rfl

theorem mem_pairs {p : Fin n × Fin n} : p ∈ pairs n ↔ p.1 < p.2 := by
  simp [pairs]

theorem diffs_subset (k : Kind) : diffs n ⊆ positive k n := by
  cases k
  · exact subset_rfl
  · rw [positive_odd]
    exact subset_union_left.trans subset_union_left
  · rw [positive_symplectic]
    exact subset_union_left.trans subset_union_left
  · rw [positive_even]
    exact subset_union_left

theorem sums_subset (k : Kind) (hk : k ≠ .linear) : sums n ⊆ positive k n := by
  cases k
  · exact absurd rfl hk
  · rw [positive_odd]
    exact subset_union_right.trans subset_union_left
  · rw [positive_symplectic]
    exact subset_union_right.trans subset_union_left
  · rw [positive_even]
    exact subset_union_right

/-- When `±e_u ± e_v` is a positive coroot, for distinct `u` and `v`. -/
def PairPos (k : Kind) (s : Bool) (u : Fin n) (t : Bool) (v : Fin n) : Prop :=
  (s = false ∧ t = true ∧ u < v) ∨ (s = true ∧ t = false ∧ v < u) ∨
    (s = false ∧ t = false ∧ k ≠ .linear)

theorem sgnAxis_add_apply (s t : Bool) (u v x : Fin n) :
    (sgnAxis s u + sgnAxis t v) x =
      (if x = u then (if s then -1 else 1) else 0) + (if x = v then (if t then -1 else 1) else 0) := by
  simp [sgnAxis_apply]

theorem mem_positive_pair (k : Kind) {u v : Fin n} (huv : u ≠ v) (s t : Bool) :
    sgnAxis s u + sgnAxis t v ∈ positive k n ↔ PairPos k s u t v := by
  constructor
  · intro h
    have hdiff : ∀ c d : Fin n, c < d → axis c - axis d = sgnAxis s u + sgnAxis t v →
        PairPos k s u t v := by
      intro c d hcd e
      have e1 := congrFun e c
      have e2 := congrFun e d
      rw [sgnAxis_add_apply] at e1 e2
      simp only [Pi.sub_apply, axis_apply] at e1 e2
      unfold PairPos
      by_cases hcu : c = u <;> by_cases hcv : c = v <;> by_cases hdu : d = u <;>
        by_cases hdv : d = v <;> cases s <;> cases t <;> simp_all <;> omega
    have hsum : ∀ c d : Fin n, c < d → axis c + axis d = sgnAxis s u + sgnAxis t v →
        s = false ∧ t = false := by
      intro c d hcd e
      have e1 := congrFun e c
      have e2 := congrFun e d
      rw [sgnAxis_add_apply] at e1 e2
      simp only [Pi.add_apply, axis_apply] at e1 e2
      by_cases hcu : c = u <;> by_cases hcv : c = v <;> by_cases hdu : d = u <;>
        by_cases hdv : d = v <;> cases s <;> cases t <;> simp_all <;> omega
    cases k
    · rw [positive_linear, diffs, mem_image] at h
      obtain ⟨⟨c, d⟩, hcd, e⟩ := h
      exact hdiff c d (mem_pairs.1 hcd) e
    · rw [positive_odd, mem_union, mem_union, diffs, sums, mem_image, mem_image, mem_image] at h
      rcases h with (⟨⟨c, d⟩, hcd, e⟩ | ⟨⟨c, d⟩, hcd, e⟩) | ⟨l, -, e⟩
      · exact hdiff c d (mem_pairs.1 hcd) e
      · obtain ⟨rfl, rfl⟩ := hsum c d (mem_pairs.1 hcd) e
        exact Or.inr (Or.inr ⟨rfl, rfl, by simp⟩)
      · exfalso
        have e1 := congrFun e l
        rw [sgnAxis_add_apply] at e1
        simp only [Pi.add_apply, axis_apply] at e1
        by_cases hlu : l = u <;> by_cases hlv : l = v <;> cases s <;> cases t <;>
          simp_all
    · rw [positive_symplectic, mem_union, mem_union, diffs, sums, mem_image, mem_image,
        mem_image] at h
      rcases h with (⟨⟨c, d⟩, hcd, e⟩ | ⟨⟨c, d⟩, hcd, e⟩) | ⟨l, -, e⟩
      · exact hdiff c d (mem_pairs.1 hcd) e
      · obtain ⟨rfl, rfl⟩ := hsum c d (mem_pairs.1 hcd) e
        exact Or.inr (Or.inr ⟨rfl, rfl, by simp⟩)
      · exfalso
        have e1 := congrFun e u
        have e2 := congrFun e v
        rw [sgnAxis_add_apply] at e1 e2
        simp only [axis_apply] at e1 e2
        by_cases hlu : l = u <;> by_cases hlv : l = v <;> cases s <;> cases t <;>
          simp_all <;> omega
    · rw [positive_even, mem_union, diffs, sums, mem_image, mem_image] at h
      rcases h with ⟨⟨c, d⟩, hcd, e⟩ | ⟨⟨c, d⟩, hcd, e⟩
      · exact hdiff c d (mem_pairs.1 hcd) e
      · obtain ⟨rfl, rfl⟩ := hsum c d (mem_pairs.1 hcd) e
        exact Or.inr (Or.inr ⟨rfl, rfl, by simp⟩)
  · rintro (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, hk⟩)
    · apply diffs_subset k
      rw [diffs, mem_image]
      exact ⟨(u, v), mem_pairs.2 h, by rw [axis_sub_axis]⟩
    · apply diffs_subset k
      rw [diffs, mem_image]
      refine ⟨(v, u), mem_pairs.2 h, ?_⟩
      rw [axis_sub_axis, add_comm]
    · apply sums_subset k hk
      rw [sums, mem_image]
      rcases lt_or_gt_of_ne huv with h | h
      · exact ⟨(u, v), mem_pairs.2 h, by rw [axis_add_axis]⟩
      · refine ⟨(v, u), mem_pairs.2 h, ?_⟩
        rw [axis_add_axis, add_comm]

theorem mem_positive_single (k : Kind) (s : Bool) (u : Fin n) :
    sgnAxis s u ∈ positive k n ↔ s = false ∧ k = .symplectic := by
  constructor
  · intro h
    have hdiff : ∀ c d : Fin n, c < d → axis c - axis d ≠ sgnAxis s u := by
      intro c d hcd e
      have e1 := congrFun e c
      have e2 := congrFun e d
      simp only [Pi.sub_apply, axis_apply, sgnAxis_apply] at e1 e2
      by_cases hcu : c = u <;> by_cases hdu : d = u <;> cases s <;> simp_all <;> omega
    have hsum : ∀ c d : Fin n, c < d → axis c + axis d ≠ sgnAxis s u := by
      intro c d hcd e
      have e1 := congrFun e c
      have e2 := congrFun e d
      simp only [Pi.add_apply, axis_apply, sgnAxis_apply] at e1 e2
      by_cases hcu : c = u <;> by_cases hdu : d = u <;> cases s <;> simp_all <;> omega
    cases k
    · rw [positive_linear, diffs, mem_image] at h
      obtain ⟨⟨c, d⟩, hcd, e⟩ := h
      exact absurd e (hdiff c d (mem_pairs.1 hcd))
    · rw [positive_odd, mem_union, mem_union, diffs, sums, mem_image, mem_image, mem_image] at h
      rcases h with (⟨⟨c, d⟩, hcd, e⟩ | ⟨⟨c, d⟩, hcd, e⟩) | ⟨l, -, e⟩
      · exact absurd e (hdiff c d (mem_pairs.1 hcd))
      · exact absurd e (hsum c d (mem_pairs.1 hcd))
      · exfalso
        have e1 := congrFun e l
        simp only [Pi.add_apply, axis_apply, sgnAxis_apply] at e1
        by_cases hlu : l = u <;> cases s <;> simp_all
    · rw [positive_symplectic, mem_union, mem_union, diffs, sums, mem_image, mem_image,
        mem_image] at h
      rcases h with (⟨⟨c, d⟩, hcd, e⟩ | ⟨⟨c, d⟩, hcd, e⟩) | ⟨l, -, e⟩
      · exact absurd e (hdiff c d (mem_pairs.1 hcd))
      · exact absurd e (hsum c d (mem_pairs.1 hcd))
      · refine ⟨?_, rfl⟩
        have e1 := congrFun e l
        simp only [axis_apply, sgnAxis_apply] at e1
        by_cases hlu : l = u <;> cases s <;> simp_all
    · rw [positive_even, mem_union, diffs, sums, mem_image, mem_image] at h
      rcases h with ⟨⟨c, d⟩, hcd, e⟩ | ⟨⟨c, d⟩, hcd, e⟩
      · exact absurd e (hdiff c d (mem_pairs.1 hcd))
      · exact absurd e (hsum c d (mem_pairs.1 hcd))
  · rintro ⟨rfl, rfl⟩
    rw [positive_symplectic, ← axis_eq_sgnAxis]
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ u))

end Axes

/-! ### The returning coroots -/

section Returning

variable (k : Kind)

/-- The condition defining `returning`. -/
abbrev Returns (a b : Signed n) (r : Lattice n) : Prop :=
  -a.act r ∈ positive k n ∧ b.act (a.act r) ∈ positive k n

theorem returns_pair_iff (a b : Signed n) {u v : Fin n} (huv : u ≠ v) (s t : Bool) :
    Returns k a b (sgnAxis s u + sgnAxis t v) ↔
      PairPos k (!(s ^^ a.flip u)) (a.perm u) (!(t ^^ a.flip v)) (a.perm v) ∧
      PairPos k ((s ^^ a.flip u) ^^ b.flip (a.perm u)) (b.perm (a.perm u))
        ((t ^^ a.flip v) ^^ b.flip (a.perm v)) (b.perm (a.perm v)) := by
  have h₁ : a.perm u ≠ a.perm v := a.perm.injective.ne huv
  have h₂ : b.perm (a.perm u) ≠ b.perm (a.perm v) := b.perm.injective.ne h₁
  rw [Returns, map_add, map_add, act_sgnAxis, act_sgnAxis, act_sgnAxis, act_sgnAxis, neg_add,
    neg_sgnAxis, neg_sgnAxis, mem_positive_pair k h₁, mem_positive_pair k h₂]

theorem returns_single_iff (a b : Signed n) (u : Fin n) :
    Returns k a b (axis u) ↔ k = .symplectic ∧ a.flip u = true ∧ b.flip (a.perm u) = true := by
  rw [Returns, axis_eq_sgnAxis, act_sgnAxis, act_sgnAxis, neg_sgnAxis, mem_positive_single,
    mem_positive_single]
  cases a.flip u <;> cases b.flip (a.perm u) <;> simp [and_comm]

end Returning

/-! ### The pieces of `positive` -/

section Pieces

theorem diffs_injOn : Set.InjOn (fun p : Fin n × Fin n => axis p.1 - axis p.2) (pairs n) := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd e
  simp only [Finset.mem_coe, mem_pairs] at hab hcd
  have e1 := congrFun e a
  have e2 := congrFun e b
  simp only [Pi.sub_apply, axis_apply] at e1 e2
  by_cases hac : a = c <;> by_cases had : a = d <;> by_cases hbc : b = c <;>
    by_cases hbd : b = d <;> simp_all
  omega

theorem sums_injOn : Set.InjOn (fun p : Fin n × Fin n => axis p.1 + axis p.2) (pairs n) := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd e
  simp only [Finset.mem_coe, mem_pairs] at hab hcd
  have e1 := congrFun e a
  have e2 := congrFun e b
  simp only [Pi.add_apply, axis_apply] at e1 e2
  by_cases hac : a = c <;> by_cases had : a = d <;> by_cases hbc : b = c <;>
    by_cases hbd : b = d <;> simp_all <;> omega

theorem double_injOn :
    Set.InjOn (fun l : Fin n => axis l + axis l) (Finset.univ : Finset (Fin n)) := by
  intro l _ m _ e
  have e1 := congrFun e l
  simp only [Pi.add_apply, axis_apply] at e1
  by_contra h
  simp [h] at e1

theorem axis_injOn : Set.InjOn (axis (n := n)) (Finset.univ : Finset (Fin n)) := by
  intro l _ m _ e
  have e1 := congrFun e l
  simp only [axis_apply] at e1
  by_contra h
  simp [h] at e1

theorem disjoint_diffs_sums : Disjoint (diffs n) (sums n) := by
  rw [Finset.disjoint_left]
  intro r h₁ h₂
  rw [diffs, mem_image] at h₁
  rw [sums, mem_image] at h₂
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := h₁
  obtain ⟨⟨c, d⟩, hcd, e⟩ := h₂
  rw [mem_pairs] at hab hcd
  have e1 := congrFun e b
  simp only [Pi.sub_apply, Pi.add_apply, axis_apply] at e1
  by_cases hbc : b = c <;> by_cases hbd : b = d <;> simp_all <;> omega

theorem disjoint_doubles :
    Disjoint (diffs n ∪ sums n) (Finset.univ.image fun l : Fin n => axis l + axis l) := by
  rw [Finset.disjoint_left]
  intro r h₁ h₂
  rw [mem_image] at h₂
  obtain ⟨l, -, rfl⟩ := h₂
  rw [mem_union, diffs, sums, mem_image, mem_image] at h₁
  rcases h₁ with ⟨⟨a, b⟩, hab, e⟩ | ⟨⟨a, b⟩, hab, e⟩
  · rw [mem_pairs] at hab
    have e1 := congrFun e l
    simp only [Pi.sub_apply, Pi.add_apply, axis_apply] at e1
    by_cases hla : l = a <;> by_cases hlb : l = b <;> simp_all
  · rw [mem_pairs] at hab
    have e1 := congrFun e l
    simp only [Pi.add_apply, axis_apply] at e1
    by_cases hla : l = a <;> by_cases hlb : l = b <;> simp_all

theorem disjoint_axes : Disjoint (diffs n ∪ sums n) (Finset.univ.image (axis (n := n))) := by
  rw [Finset.disjoint_left]
  intro r h₁ h₂
  rw [mem_image] at h₂
  obtain ⟨l, -, rfl⟩ := h₂
  rw [mem_union, diffs, sums, mem_image, mem_image] at h₁
  rcases h₁ with ⟨⟨a, b⟩, hab, e⟩ | ⟨⟨a, b⟩, hab, e⟩
  · rw [mem_pairs] at hab
    have e1 := congrFun e b
    simp only [Pi.sub_apply, axis_apply] at e1
    by_cases hla : b = a <;> by_cases hlb : b = l <;> simp_all
  · rw [mem_pairs] at hab
    have e1 := congrFun e a
    have e2 := congrFun e b
    simp only [Pi.add_apply, axis_apply] at e1 e2
    by_cases hla : a = l <;> by_cases hlb : b = l <;> simp_all
    omega

theorem cast_sub_apply {u v : Fin n} (huv : u ≠ v) (i : Fin n) :
    (((axis u - axis v) i : ℤ) : ZMod 2) =
      (if i = u then 1 else 0) + (if i = v then 1 else 0) := by
  by_cases hiu : i = u <;> by_cases hiv : i = v
  · exact absurd (hiu.symm.trans hiv) huv
  all_goals simp [axis_apply, hiu, hiv, huv, Ne.symm huv]

theorem cast_add_apply (u v i : Fin n) :
    (((axis u + axis v) i : ℤ) : ZMod 2) =
      (if i = u then 1 else 0) + (if i = v then 1 else 0) := by
  by_cases hiu : i = u <;> by_cases hiv : i = v <;> simp [axis_apply, hiu, hiv]

theorem cast_axis_apply (l i : Fin n) :
    ((axis l i : ℤ) : ZMod 2) = if i = l then 1 else 0 := by
  by_cases h : i = l <;> simp [axis_apply, h]

end Pieces

/-! ### Parities of the defect and of the crossing counts -/

section Parity

variable (k : Kind)

/-- The parity contributed by the coroots `e_u - e_v` and `e_u + e_v` to `returning`. -/
def pairCount (a b : Signed n) (u v : Fin n) : ZMod 2 :=
  (if Returns k a b (axis u - axis v) then 1 else 0) +
    (if k = .linear then 0 else if Returns k a b (axis u + axis v) then 1 else 0)

theorem pair_sum (F : Fin n → Fin n → ZMod 2) (i : Fin n) :
    ∑ p ∈ pairs n, F p.1 p.2 * ((if i = p.1 then 1 else 0) + (if i = p.2 then 1 else 0)) =
      ∑ j, ((if i < j then F i j else 0) + (if j < i then F j i else 0)) := by
  rw [pairs, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_add_distrib]
  dsimp only
  have h₁ : ∀ u v : Fin n,
      (if u < v then F u v * ((if i = u then 1 else 0) + (if i = v then 1 else 0)) else 0) =
        (if u < v then F u v * (if i = u then 1 else 0) else 0) +
          (if u < v then F u v * (if i = v then 1 else 0) else 0) := by
    intro u v
    split_ifs <;> ring
  simp_rw [h₁, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro u _ hu
      simp [Ne.symm hu]
    · simp
  · apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_eq_single i]
    · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · simp

theorem defect_parity (a b : Signed n) (i : Fin n) :
    ((defect k a b i : ℤ) : ZMod 2) =
      ∑ j, ((if i < j then pairCount k a b i j else 0) +
        (if j < i then pairCount k a b j i else 0)) +
      (if k = .symplectic ∧ a.flip i = true ∧ b.flip (a.perm i) = true then 1 else 0) := by
  have h₀ : ((defect k a b i : ℤ) : ZMod 2) =
      ∑ r ∈ positive k n, if Returns k a b r then ((r i : ℤ) : ZMod 2) else 0 := by
    rw [defect, Finset.sum_apply, Int.cast_sum, returning, Finset.sum_filter]
  have hd : ∑ r ∈ diffs n, (if Returns k a b r then ((r i : ℤ) : ZMod 2) else 0) =
      ∑ p ∈ pairs n, (if Returns k a b (axis p.1 - axis p.2) then 1 else 0) *
        ((if i = p.1 then 1 else 0) + (if i = p.2 then 1 else 0)) := by
    rw [diffs, Finset.sum_image diffs_injOn]
    apply Finset.sum_congr rfl
    intro p hp
    rw [cast_sub_apply (ne_of_lt (mem_pairs.1 hp))]
    split_ifs <;> simp
  have hs : ∑ r ∈ sums n, (if Returns k a b r then ((r i : ℤ) : ZMod 2) else 0) =
      ∑ p ∈ pairs n, (if Returns k a b (axis p.1 + axis p.2) then 1 else 0) *
        ((if i = p.1 then 1 else 0) + (if i = p.2 then 1 else 0)) := by
    rw [sums, Finset.sum_image sums_injOn]
    apply Finset.sum_congr rfl
    intro p _
    rw [cast_add_apply]
    split_ifs <;> simp
  rw [h₀, ← pair_sum (pairCount k a b) i]
  simp only [pairCount, add_mul, Finset.sum_add_distrib]
  cases k
  · rw [Finset.sum_congr positive_linear (fun _ _ => rfl), hd]
    simp
  · rw [Finset.sum_congr positive_odd (fun _ _ => rfl), Finset.sum_union disjoint_doubles, Finset.sum_union disjoint_diffs_sums, hd,
      hs, Finset.sum_image double_injOn]
    have : ∀ l : Fin n, (if Returns .odd a b (axis l + axis l) then
        (((axis l + axis l) i : ℤ) : ZMod 2) else 0) = 0 := by
      intro l
      rw [cast_add_apply]
      split_ifs <;> decide
    rw [Finset.sum_congr rfl (fun l _ => this l), Finset.sum_const_zero, add_zero]
    simp
  · rw [Finset.sum_congr positive_symplectic (fun _ _ => rfl), Finset.sum_union disjoint_axes, Finset.sum_union disjoint_diffs_sums,
      hd, hs, Finset.sum_image axis_injOn]
    have : ∑ l : Fin n, (if Returns .symplectic a b (axis l) then
        ((axis l i : ℤ) : ZMod 2) else 0) =
        if Returns .symplectic a b (axis i) then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp [cast_axis_apply]
      · intro l _ hl
        simp [cast_axis_apply, Ne.symm hl]
      · simp
    rw [this]
    simp only [returns_single_iff]
    simp
  · rw [Finset.sum_congr positive_even (fun _ _ => rfl), Finset.sum_union disjoint_diffs_sums,
      hd, hs]
    simp

/-- The condition counted by `crossings`. -/
abbrev CrossTerm (w : Signed n) (i j : Fin n) : Prop :=
  (i < j ∧ (w.flip i = true ∨ w.perm j < w.perm i)) ∨
    (j < i ∧ w.flip j = true ∧ w.perm j < w.perm i)

theorem crossings_parity (w : Signed n) (i : Fin n) :
    ((crossings w i : ℕ) : ZMod 2) = ∑ j, if CrossTerm w i j then 1 else 0 := by
  rw [crossings, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

variable {k}

/-- The parity identity for one pair of distinct axes. -/
theorem pair_parity {a b : Signed n} (ha : a.valid k) (hb : b.valid k) (i j : Fin n) :
    (if CrossTerm a i j then 1 else 0) + (if CrossTerm b (a.perm i) (a.perm j) then 1 else 0) +
      (if CrossTerm (b.comp a) i j then 1 else 0) +
      ((if i < j then pairCount k a b i j else 0) + (if j < i then pairCount k a b j i else 0)) =
      (0 : ZMod 2) := by
  rcases eq_or_ne i j with rfl | hij
  · simp [CrossTerm]
  have h₁ : a.perm i ≠ a.perm j := a.perm.injective.ne hij
  have h₂ : b.perm (a.perm i) ≠ b.perm (a.perm j) := b.perm.injective.ne h₁
  simp only [pairCount, axis_sub_axis, axis_add_axis, returns_pair_iff k a b hij,
    returns_pair_iff k a b hij.symm, PairPos, CrossTerm, Signed.comp, Equiv.trans_apply]
  by_cases hk : k = .linear
  · subst hk
    simp only [ha rfl, hb rfl]
    rcases lt_or_gt_of_ne hij with h | h <;> rcases lt_or_gt_of_ne h₁ with h' | h' <;>
      rcases lt_or_gt_of_ne h₂ with h'' | h'' <;>
      simp [h, lt_asymm h, h', lt_asymm h', h'', lt_asymm h''] <;> decide
  · rcases lt_or_gt_of_ne hij with h | h <;> rcases lt_or_gt_of_ne h₁ with h' | h' <;>
      rcases lt_or_gt_of_ne h₂ with h'' | h'' <;>
      by_cases hA : a.flip i = true <;> by_cases hB : a.flip j = true <;>
      by_cases hC : b.flip (a.perm i) = true <;> by_cases hD : b.flip (a.perm j) = true <;>
      simp [hk, hA, hB, hC, hD, h, lt_asymm h, h', lt_asymm h', h'', lt_asymm h''] <;> decide

theorem zmod_two_rearrange (A B C X : ZMod 2) : X = A + B + C + (A + B + C + X) := by
  revert A B C X
  decide

/-- The crossing counts of `a`, `b` and `ba` and the defect at `i` have total parity
given by the returning short coroot of type C. -/
theorem parity {a b : Signed n} (ha : a.valid k) (hb : b.valid k) (i : Fin n) :
    ((crossings a i : ℕ) : ZMod 2) + ((crossings b (a.perm i) : ℕ) : ZMod 2) +
      ((crossings (b.comp a) i : ℕ) : ZMod 2) + ((defect k a b i : ℤ) : ZMod 2) =
      if k = .symplectic ∧ a.flip i = true ∧ b.flip (a.perm i) = true then 1 else 0 := by
  rw [crossings_parity, crossings_parity, crossings_parity, defect_parity,
    ← Equiv.sum_comp a.perm (fun m => if CrossTerm b (a.perm i) m then (1 : ZMod 2) else 0)]
  have key := pair_parity ha hb i
  calc _ = ∑ j, ((if CrossTerm a i j then 1 else 0) +
          (if CrossTerm b (a.perm i) (a.perm j) then 1 else 0) +
          (if CrossTerm (b.comp a) i j then 1 else 0) +
          ((if i < j then pairCount k a b i j else 0) +
            (if j < i then pairCount k a b j i else 0))) +
        (if k = .symplectic ∧ a.flip i = true ∧ b.flip (a.perm i) = true then 1 else 0) := by
        simp only [Finset.sum_add_distrib]
        ring
    _ = _ := by simp only [key, Finset.sum_const_zero, zero_add]

theorem flips_parity (w : Signed n) :
    ((w.flips.card : ℕ) : ZMod 2) = ∑ i, if w.flip i = true then 1 else 0 := by
  rw [Signed.flips, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem flips_comp_parity (a b : Signed n) :
    (((b.comp a).flips.card : ℕ) : ZMod 2) =
      ((b.flips.card : ℕ) : ZMod 2) + ((a.flips.card : ℕ) : ZMod 2) := by
  rw [flips_parity, flips_parity, flips_parity,
    ← Equiv.sum_comp a.perm (fun m => if b.flip m = true then (1 : ZMod 2) else 0),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Signed.comp]
  by_cases hx : a.flip i = true <;> by_cases hy : b.flip (a.perm i) = true <;>
    simp +decide [hx, hy]

end Parity

/-! ### The columns of the product -/

section Columns

variable {k : Kind} (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
theorem parSign_zero : parSign K 0 = 1 := by
  simp [parSign]

omit [CharZero K] in
theorem parSign_one : parSign K 1 = -1 := by
  simp [parSign, ZMod.val_one]

omit [CharZero K] in
theorem parSign_eq_or (e : ZMod 2) : parSign K e = 1 ∨ parSign K e = -1 :=
  neg_one_pow_eq_or K e.val

theorem comp_flip (a b : Signed n) (i : Fin n) :
    (b.comp a).flip i = (a.flip i ^^ b.flip (a.perm i)) := rfl

theorem comp_perm (a b : Signed n) (i : Fin n) :
    (b.comp a).perm i = b.perm (a.perm i) := rfl

omit [CharZero K] in
theorem sign_defect {a b : Signed n} (ha : a.valid k) (hb : b.valid k) (i : Fin n) :
    parSign K ((defect k a b i : ℤ) : ZMod 2) =
      parSign K (crossings a i) * parSign K (crossings b (a.perm i)) *
        parSign K (crossings (b.comp a) i) *
        (if k = .symplectic ∧ a.flip i = true ∧ b.flip (a.perm i) = true then -1 else 1) := by
  rw [zmod_two_rearrange (crossings a i : ZMod 2) (crossings b (a.perm i))
    (crossings (b.comp a) i) ((defect k a b i : ℤ) : ZMod 2), parity ha hb i,
    parSign_add, parSign_add, parSign_add]
  split_ifs <;> simp [parSign_zero, parSign_one]

theorem coeff_comp_left {a b : Signed n} (ha : a.valid k) (hb : b.valid k) (i : Fin n) :
    coeff k K b (row k a (left k i)) * coeff k K a (left k i) =
      coeff k K (b.comp a) (left k i) * (-1 : K) ^ exponent k (defect k a b) (left k i) := by
  have hlin : a.flip i = true → k ≠ .linear := fun hf hk => by
    rw [ha hk i] at hf
    exact Bool.false_ne_true hf
  have hκ := flipScalar_ne_zero k K
  rw [exponent_left, neg_one_zpow_eq_parSign, sign_defect K ha hb, coeff_left, coeff_left,
    row_left, leading_eq, leading_eq, comp_flip]
  rcases parSign_eq_or K (crossings (b.comp a) i : ZMod 2) with hc | hc <;> rw [hc] <;>
    cases hfa : a.flip i <;> cases hfb : b.flip (a.perm i)
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals first
    | rw [coeff_left, leading_eq]
    | rw [coeff_rev_left k K (hlin hfa), leading_eq]
  all_goals
    by_cases hsym : k = .symplectic <;> simp [hsym, hfb, parSign_inv] at hκ ⊢ <;> field_simp

theorem coeff_comp_rev_left (hk : k ≠ .linear) {a b : Signed n} (ha : a.valid k)
    (hb : b.valid k) (i : Fin n) :
    coeff k K b (row k a (left k i).rev) * coeff k K a (left k i).rev =
      coeff k K (b.comp a) (left k i).rev *
        (-1 : K) ^ exponent k (defect k a b) (left k i).rev := by
  have hκ := flipScalar_ne_zero k K
  rw [exponent_rev_left k hk, neg_one_zpow_eq_parSign, Int.cast_neg, ZMod.neg_eq_self_mod_two,
    sign_defect K ha hb, coeff_rev_left k K hk, coeff_rev_left k K hk, row_rev_left k hk,
    leading_eq, leading_eq, comp_flip]
  rcases parSign_eq_or K (crossings (b.comp a) i : ZMod 2) with hc | hc <;> rw [hc] <;>
    cases hfa : a.flip i <;> cases hfb : b.flip (a.perm i)
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals first
    | rw [coeff_left, leading_eq]
    | rw [coeff_rev_left k K hk, leading_eq]
  all_goals
    by_cases hsym : k = .symplectic <;> simp [hsym, hfb, parSign_inv] at hκ ⊢ <;> field_simp

omit [CharZero K] in
theorem coeff_comp_middle (a b : Signed n) (c : Coord k n) (h₁ : ¬ c.val < n)
    (h₂ : ¬ c.rev.val < n) :
    coeff k K b (row k a c) * coeff k K a c =
      coeff k K (b.comp a) c * (-1 : K) ^ exponent k (defect k a b) c := by
  rw [row_middle k a c h₁ h₂, coeff_middle k K b c h₁ h₂, coeff_middle k K a c h₁ h₂,
    coeff_middle k K (b.comp a) c h₁ h₂, exponent_middle k _ c h₁ h₂, zpow_zero, mul_one,
    neg_one_pow_eq_parSign, neg_one_pow_eq_parSign, neg_one_pow_eq_parSign, ← parSign_add,
    flips_comp_parity]

end Columns

/-- The product law `N(b) N(a) = N(ba) x(-1)` for the classical Tits matrices, where `x` is
the sum of the returning coroots. -/
theorem matrixProduct : MatrixProductStatement.{u} := by
  intro k n K _ _ a b ha hb
  ext r c
  rw [matrix_mul_matrix_apply, torus, Matrix.mul_diagonal]
  simp only [matrix, row_comp b ha c, Units.val_neg, Units.val_one]
  split_ifs with h
  · rcases coord_cases k c with ⟨i, rfl⟩ | ⟨hk, i, rfl⟩ | ⟨h₁, h₂⟩
    · exact coeff_comp_left K ha hb i
    · exact coeff_comp_rev_left K hk ha hb i
    · exact coeff_comp_middle K a b c h₁ h₂
  · simp

end Langlands.Endoscopy.ClassicalTits
