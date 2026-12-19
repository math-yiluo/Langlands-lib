import Langlands.Endoscopy.Classical.SelfDualBlocks
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # The long Weyl permutation of a self-dual labelling and monomial matrices

For monotone integer labels of the coordinates with `lab (rev x) = -lab x`, the
permutation `σ = rev ∘ τ`, where `τ` reverses each label block, is the
coordinate permutation of `w₀ w₀^M`. Monomial matrices along `σ` reverse the
labels.
-/

namespace Langlands.Endoscopy.SelfDualBlocks

open GeneralLinear
open scoped Matrix

universe u

variable {N : ℕ}

/-- A downward closed set of coordinates is the set of coordinates below its size. -/
theorem mem_iff_lt_card_of_downward (S : Finset (Fin N))
    (hS : ∀ x y : Fin N, y ≤ x → x ∈ S → y ∈ S) (x : Fin N) :
    x ∈ S ↔ (x : ℕ) < S.card := by
  constructor
  · intro hx
    have hsub : Finset.Iic x ⊆ S := fun y hy => hS x y (Finset.mem_Iic.mp hy) hx
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hlt
    by_contra hx
    have hsub : S ⊆ Finset.Iio x := fun y hy =>
      Finset.mem_Iio.mpr (lt_of_not_ge fun h => hx (hS y x h hy))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

theorem eq_of_forall_lt_iff {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (h : ∀ x : Fin N, (x : ℕ) < a ↔ (x : ℕ) < b) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hab | hab
  · have := (h ⟨a, by omega⟩).mpr hab
    exact lt_irrefl _ this
  · have := (h ⟨b, by omega⟩).mp hab
    exact lt_irrefl _ this

section Blocks

variable (lab : Fin N → ℤ)

/-- Labels changing sign under the reversal of the coordinates. -/
def IsSelfDual : Prop := ∀ x, lab x.rev = -lab x

/-- The first coordinate of the label block of `y`. -/
def blockStart (y : Fin N) : ℕ := (Finset.univ.filter fun x => lab x < lab y).card

/-- One past the last coordinate of the label block of `y`. -/
def blockEnd (y : Fin N) : ℕ := (Finset.univ.filter fun x => lab x ≤ lab y).card

variable {lab}

theorem lt_blockStart_iff (hlab : Monotone lab) (x y : Fin N) :
    (x : ℕ) < blockStart lab y ↔ lab x < lab y := by
  rw [blockStart, ← mem_iff_lt_card_of_downward, Finset.mem_filter]
  · simp
  · intro a b hba ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (hlab hba).trans_lt ha

theorem lt_blockEnd_iff (hlab : Monotone lab) (x y : Fin N) :
    (x : ℕ) < blockEnd lab y ↔ lab x ≤ lab y := by
  rw [blockEnd, ← mem_iff_lt_card_of_downward, Finset.mem_filter]
  · simp
  · intro a b hba ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (hlab hba).trans ha

theorem blockStart_le (hlab : Monotone lab) (y : Fin N) : blockStart lab y ≤ y := by
  by_contra h
  exact lt_irrefl _ ((lt_blockStart_iff hlab y y).mp (by omega))

theorem lt_blockEnd (hlab : Monotone lab) (y : Fin N) : (y : ℕ) < blockEnd lab y :=
  (lt_blockEnd_iff hlab y y).mpr le_rfl

theorem blockEnd_le (y : Fin N) : blockEnd lab y ≤ N := by
  have := Finset.card_le_univ (Finset.univ.filter fun x : Fin N => lab x ≤ lab y)
  simpa [blockEnd] using this

theorem blockStart_le_blockEnd (y : Fin N) : blockStart lab y ≤ blockEnd lab y := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hx.le

theorem lab_eq_iff (hlab : Monotone lab) (x y : Fin N) :
    lab x = lab y ↔ blockStart lab y ≤ x ∧ (x : ℕ) < blockEnd lab y := by
  rw [lt_blockEnd_iff hlab, ← not_lt, lt_blockStart_iff hlab]
  constructor
  · intro h
    exact ⟨fun h' => lt_irrefl _ (h ▸ h'), h.le⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm h2 (not_lt.mp h1)

theorem blockStart_congr {x y : Fin N} (h : lab x = lab y) :
    blockStart lab x = blockStart lab y := by
  simp only [blockStart, h]

theorem blockEnd_congr {x y : Fin N} (h : lab x = lab y) :
    blockEnd lab x = blockEnd lab y := by
  simp only [blockEnd, h]

theorem blockStart_rev (hlab : Monotone lab) (hdual : IsSelfDual lab) (y : Fin N) :
    blockStart lab y.rev = N - blockEnd lab y := by
  have he := blockEnd_le (lab := lab) y
  refine eq_of_forall_lt_iff ?_ (Nat.sub_le _ _) fun x => ?_
  · exact (blockStart_le hlab y.rev).trans (Fin.is_lt _).le
  rw [lt_blockStart_iff hlab, hdual y]
  have h1 := lt_blockEnd_iff hlab x.rev y
  rw [hdual x, Fin.val_rev] at h1
  constructor
  · intro h
    have : ¬ (N - (x + 1) < blockEnd lab y) := fun h' => by
      have := h1.mp h'
      omega
    omega
  · intro h
    by_contra h'
    have := h1.mpr (by omega)
    omega

theorem blockEnd_rev (hlab : Monotone lab) (hdual : IsSelfDual lab) (y : Fin N) :
    blockEnd lab y.rev = N - blockStart lab y := by
  have h := blockStart_rev hlab hdual y.rev
  rw [Fin.rev_rev] at h
  have h1 := blockEnd_le (lab := lab) y.rev
  have h2 := blockStart_le_blockEnd (lab := lab) y.rev
  omega

variable (lab)

/-- Reversal inside each label block. -/
def blockReverse (hlab : Monotone lab) (y : Fin N) : Fin N :=
  ⟨blockStart lab y + blockEnd lab y - 1 - y, by
    have := blockStart_le hlab y
    have := lt_blockEnd hlab y
    have := blockEnd_le (lab := lab) y
    omega⟩

variable {lab}

theorem val_blockReverse (hlab : Monotone lab) (y : Fin N) :
    (blockReverse lab hlab y : ℕ) = blockStart lab y + blockEnd lab y - 1 - y := rfl

theorem lab_blockReverse (hlab : Monotone lab) (y : Fin N) :
    lab (blockReverse lab hlab y) = lab y := by
  rw [lab_eq_iff hlab, val_blockReverse]
  have := blockStart_le hlab y
  have := lt_blockEnd hlab y
  omega

theorem blockReverse_blockReverse (hlab : Monotone lab) (y : Fin N) :
    blockReverse lab hlab (blockReverse lab hlab y) = y := by
  apply Fin.ext
  rw [val_blockReverse, val_blockReverse, blockStart_congr (lab_blockReverse hlab y),
    blockEnd_congr (lab_blockReverse hlab y)]
  have := blockStart_le hlab y
  have := lt_blockEnd hlab y
  omega

theorem blockReverse_rev (hlab : Monotone lab) (hdual : IsSelfDual lab) (y : Fin N) :
    blockReverse lab hlab y.rev = (blockReverse lab hlab y).rev := by
  apply Fin.ext
  rw [val_blockReverse, Fin.val_rev, Fin.val_rev, val_blockReverse, blockStart_rev hlab hdual,
    blockEnd_rev hlab hdual]
  have := blockStart_le hlab y
  have := lt_blockEnd hlab y
  have := blockEnd_le (lab := lab) y
  omega

variable (lab)

/-- The coordinate permutation `rev ∘ τ` of the long Weyl element `w₀ w₀^M`. -/
def longPerm (hlab : Monotone lab) (hdual : IsSelfDual lab) : Equiv.Perm (Fin N) :=
  Function.Involutive.toPerm (fun y => (blockReverse lab hlab y).rev) fun y => by
    simp only [← blockReverse_rev hlab hdual, Fin.rev_rev, blockReverse_blockReverse]

variable {lab}

theorem longPerm_apply (hlab : Monotone lab) (hdual : IsSelfDual lab) (y : Fin N) :
    longPerm lab hlab hdual y = (blockReverse lab hlab y).rev := rfl

theorem longPerm_longPerm (hlab : Monotone lab) (hdual : IsSelfDual lab) (y : Fin N) :
    longPerm lab hlab hdual (longPerm lab hlab hdual y) = y :=
  Function.Involutive.toPerm_involutive _ y

theorem longPerm_symm (hlab : Monotone lab) (hdual : IsSelfDual lab) :
    (longPerm lab hlab hdual).symm = longPerm lab hlab hdual := by
  refine Equiv.ext fun y => ?_
  rw [Equiv.symm_apply_eq, longPerm_longPerm]

theorem lab_longPerm (hlab : Monotone lab) (hdual : IsSelfDual lab) (y : Fin N) :
    lab (longPerm lab hlab hdual y) = -lab y := by
  rw [longPerm_apply, hdual (blockReverse lab hlab y), lab_blockReverse hlab y]

theorem longPerm_rev (hlab : Monotone lab) (hdual : IsSelfDual lab) (y : Fin N) :
    longPerm lab hlab hdual y.rev = (longPerm lab hlab hdual y).rev := by
  rw [longPerm_apply, longPerm_apply, blockReverse_rev hlab hdual]

theorem longPerm_eq_self_iff (hlab : Monotone lab) (hdual : IsSelfDual lab) (y : Fin N) :
    longPerm lab hlab hdual y = y ↔ lab y = 0 := by
  constructor
  · intro h
    have := lab_longPerm hlab hdual y
    rw [h] at this
    omega
  · intro h
    have hs : blockStart lab y.rev = blockStart lab y :=
      blockStart_congr (by rw [hdual, h, neg_zero])
    rw [blockStart_rev hlab hdual] at hs
    apply Fin.ext
    rw [longPerm_apply, Fin.val_rev, val_blockReverse]
    have := blockStart_le hlab y
    have := lt_blockEnd hlab y
    have := blockEnd_le (lab := lab) y
    omega

theorem longPerm_sq (hlab : Monotone lab) (hdual : IsSelfDual lab) :
    longPerm lab hlab hdual ^ 2 = 1 := by
  ext y
  simp [sq, longPerm_longPerm]

/-- Reversal matches the coordinates of negative label with those of positive label. -/
theorem card_neg_eq_card_pos (hdual : IsSelfDual lab) :
    (Finset.univ.filter fun x : Fin N => lab x < 0).card =
      (Finset.univ.filter fun x : Fin N => 0 < lab x).card := by
  refine Finset.card_bij (fun x _ => x.rev) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hdual]
    omega
  · intro x _ y _ h
    exact Fin.rev_injective h
  · intro y hy
    refine ⟨y.rev, ?_, Fin.rev_rev y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [hdual]
    omega

variable (lab) in
theorem card_neg_add_card_zero_add_card_pos :
    (Finset.univ.filter fun x : Fin N => lab x < 0).card +
      (Finset.univ.filter fun x : Fin N => lab x = 0).card +
      (Finset.univ.filter fun x : Fin N => 0 < lab x).card = N := by
  rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
  · have hu : ((Finset.univ.filter fun x : Fin N => lab x < 0) ∪
        (Finset.univ.filter fun x : Fin N => lab x = 0)) ∪
        (Finset.univ.filter fun x : Fin N => 0 < lab x) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [hu, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    omega

/-- The sign of the long permutation counts the coordinates of negative label. -/
theorem sign_longPerm (hlab : Monotone lab) (hdual : IsSelfDual lab) :
    Equiv.Perm.sign (longPerm lab hlab hdual) =
      (-1) ^ (Finset.univ.filter fun x : Fin N => lab x < 0).card := by
  rw [Equiv.Perm.sign_of_pow_two_eq_one (longPerm_sq hlab hdual)]
  congr 1
  have hfix : Fintype.card (Function.fixedPoints (longPerm lab hlab hdual)) =
      (Finset.univ.filter fun x : Fin N => lab x = 0).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.mem_fixedPoints,
      Function.IsFixedPt, longPerm_eq_self_iff hlab hdual]
  have hneg := card_neg_eq_card_pos hdual
  have htot := card_neg_add_card_zero_add_card_pos lab
  rw [hfix, Fintype.card_fin]
  omega

end Blocks

/-! ### Monomial matrices -/

section Monomial

variable {R : Type u} [CommRing R]

/-- The invertible matrix sending `e y` to `c y • e (σ y)`. -/
def monomial (σ : Equiv.Perm (Fin N)) (c : Fin N → Rˣ) : GeneralLinear N R where
  val := Matrix.of fun x y => if x = σ y then (c y : R) else 0
  inv := Matrix.of fun x y => if y = σ x then ((c x)⁻¹ : Rˣ) else 0
  val_inv := by
    ext x z
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm x)]
    · simp only [Matrix.of_apply, Equiv.apply_symm_apply, ite_true, Matrix.one_apply]
      by_cases h : x = z
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro y _ hy
      simp only [Matrix.of_apply]
      rw [ite_eq_right (fun h => hy (by rw [h, Equiv.symm_apply_apply])), zero_mul]
    · simp
  inv_val := by
    ext x z
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ x)]
    · simp only [Matrix.of_apply, ite_true, Matrix.one_apply, σ.injective.eq_iff]
      by_cases h : x = z
      · subst h; simp
      · simp [h]
    · intro y _ hy
      simp only [Matrix.of_apply]
      rw [ite_eq_right hy, zero_mul]
    · simp

theorem monomial_apply (σ : Equiv.Perm (Fin N)) (c : Fin N → Rˣ) (x y : Fin N) :
    (monomial σ c : Matrix (Fin N) (Fin N) R) x y = if x = σ y then (c y : R) else 0 := rfl

theorem monomial_inv_apply (σ : Equiv.Perm (Fin N)) (c : Fin N → Rˣ) (x y : Fin N) :
    (((monomial σ c)⁻¹ : GeneralLinear N R) : Matrix (Fin N) (Fin N) R) x y =
      if y = σ x then (((c x)⁻¹ : Rˣ) : R) else 0 := rfl

theorem monomial_isReversing {lab : Fin N → ℤ} (σ : Equiv.Perm (Fin N)) (c : Fin N → Rˣ)
    (hσ : ∀ y, lab (σ y) = -lab y) : IsReversing lab (monomial σ c) := by
  constructor
  · intro x y h
    rw [monomial_apply] at h
    split_ifs at h with hxy
    · rw [hxy, hσ, neg_neg]
    · exact absurd rfl h
  · intro x y h
    rw [monomial_inv_apply] at h
    split_ifs at h with hxy
    · rw [hxy, hσ]
    · exact absurd rfl h

theorem coe_monomial (σ : Equiv.Perm (Fin N)) (c : Fin N → Rˣ) :
    (monomial σ c : Matrix (Fin N) (Fin N) R) =
      σ⁻¹.permMatrix R * Matrix.diagonal fun y => (c y : R) := by
  ext x y
  rw [monomial_apply, Matrix.mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.Perm.inv_def]
  by_cases h : x = σ y
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [← h', Equiv.apply_symm_apply])), zero_mul]

theorem det_monomial (σ : Equiv.Perm (Fin N)) (c : Fin N → Rˣ) :
    (monomial σ c : Matrix (Fin N) (Fin N) R).det =
      (Equiv.Perm.sign σ : ℤ) * ∏ y, (c y : R) := by
  rw [coe_monomial, Matrix.det_mul, Matrix.det_permutation, Matrix.det_diagonal,
    Equiv.Perm.sign_inv]

/-- The form `J` with entries `s x` at `(x, rev x)` is preserved by a monomial matrix
along a permutation commuting with `rev` whose coefficients satisfy
`c y * c (rev y) * s (σ y) = s y`. -/
theorem monomial_transpose_mul_mul (σ : Equiv.Perm (Fin N)) (c : Fin N → Rˣ)
    (s : Fin N → R) (hrev : ∀ y, σ y.rev = (σ y).rev)
    (hc : ∀ y, (c y : R) * c y.rev * s (σ y) = s y) :
    (monomial σ c : Matrix (Fin N) (Fin N) R)ᵀ *
        (Matrix.of fun x y => if y = x.rev then s x else 0) *
        (monomial σ c : Matrix (Fin N) (Fin N) R) =
      Matrix.of fun x y => if y = x.rev then s x else 0 := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ y)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σ x)]
    · simp only [Matrix.transpose_apply, monomial_apply, Matrix.of_apply, ite_true]
      by_cases h : y = x.rev
      · subst h
        rw [ite_eq_left (hrev x), ite_eq_left rfl, ← hc x]
        ring
      · rw [ite_eq_right (fun h' => h (σ.injective (h'.trans (hrev x).symm))), ite_eq_right h]
        ring
    · intro a _ ha
      simp only [Matrix.transpose_apply, monomial_apply]
      rw [ite_eq_right ha, zero_mul]
    · simp
  · intro b _ hb
    simp only [monomial_apply]
    rw [ite_eq_right hb, mul_zero]
  · simp

end Monomial

end Langlands.Endoscopy.SelfDualBlocks
