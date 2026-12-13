import Langlands.Group.GL.IntegralReduction
import Mathlib.GroupTheory.Index

/-! # Counting cosets by conjugating a coordinate projection -/

noncomputable section

namespace Langlands.GeneralLinear.CartanBlock

open Matrix

variable {d : ℕ} {k : Type*} [Field k] (r : ℕ)

/-- Positions in the upper right rectangle cut off by the first `r` coordinates. -/
abbrev Block (d r : ℕ) := {ij : Fin d × Fin d // ij.1.val < r ∧ r ≤ ij.2.val}

/-- Extend the upper right block by zero. -/
def rectangle (x : Block d r → k) : Matrix (Fin d) (Fin d) k :=
  Matrix.of fun i j => if h : i.val < r ∧ r ≤ j.val then x ⟨(i,j),h⟩ else 0

lemma rectangle_sq (x : Block d r → k) : rectangle r x * rectangle r x = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases h : l.val < r
  · simp [rectangle, not_le.mpr h]
  · simp [rectangle, h]

/-- The unipotent shear with the given rectangular block. -/
def shear (x : Block d r → k) : GeneralLinear d k :=
  ⟨1 + rectangle r x, 1 - rectangle r x,
    by rw [add_mul, one_mul, mul_sub, mul_one, rectangle_sq, sub_zero, sub_add_cancel],
    by rw [sub_mul, one_mul, mul_add, mul_one, rectangle_sq, add_zero, add_sub_cancel_right]⟩

/-- Projection onto the last coordinates. -/
def proj (d : ℕ) (k : Type*) [Field k] (r : ℕ) : Matrix (Fin d) (Fin d) k :=
  diagonal (fun i => if i.val < r then 0 else 1)

/-- Change in the projection under conjugation by `A`. -/
def delta (A : GeneralLinear d k) := A.val * proj d k r * (A⁻¹).val - proj d k r

lemma delta_shear (x : Block d r → k) : delta r (shear r x) = rectangle r x := by
  have h₁ : rectangle r x * proj d k r = rectangle r x := by
    ext i j
    by_cases h : j.val < r <;> simp [proj, rectangle, h, show r ≤ j.val ↔ ¬j.val < r from not_lt.symm]
  have h₂ : proj d k r * rectangle r x = 0 := by
    ext i j
    by_cases h : i.val < r <;> simp [proj, rectangle, h]
  change (1 + rectangle r x) * proj d k r * (1 - rectangle r x) - proj d k r = _
  rw [add_mul, one_mul, h₁, mul_sub, mul_one, add_mul, h₂, rectangle_sq, add_zero,
      sub_zero, add_sub_cancel_left]

lemma delta_zero_iff (A : GeneralLinear d k)
    (h : ∀ i j : Fin d, r ≤ i.val → j.val < r → A i j = 0) :
    delta r A = 0 ↔ ∀ i j : Fin d, i.val < r → r ≤ j.val → A i j = 0 := by
  have he : delta r A = 0 ↔ A.val * proj d k r = proj d k r * A.val := by
    rw [delta, sub_eq_zero]
    constructor
    · intro e
      simpa only [mul_assoc, Units.inv_mul, mul_one] using congrArg (· * A.val) e
    · intro e
      rw [e, mul_assoc, Units.mul_inv, mul_one]
  rw [he]
  constructor
  · intro e i j hi hj
    simpa [proj, hi, not_lt.mpr hj] using congrArg (fun M => M i j) e
  · intro e
    ext i j
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · simp [proj, hi, hj]
    · simp [proj, hi, hj, e i j hi (le_of_not_gt hj)]
    · simp [proj, hi, hj, h i j (le_of_not_gt hi) hj]
    · simp [proj, hi, hj]

lemma delta_outside (A : GeneralLinear d k)
    (h : ∀ i j : Fin d, r ≤ i.val → j.val < r → A i j = 0)
    (h' : ∀ i j : Fin d, r ≤ i.val → j.val < r → (A⁻¹) i j = 0)
    (i j : Fin d) (hij : ¬ (i.val < r ∧ r ≤ j.val)) : delta r A i j = 0 := by
  have e : delta r A = (A.val * proj d k r - proj d k r * A.val) * (A⁻¹).val := by
    rw [sub_mul, mul_assoc (proj _ _ _), Units.mul_inv, mul_one, delta]
  rw [e, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hi : i.val < r <;> by_cases hl : l.val < r
  · simp [proj, hi, hl]
  · rw [show (A⁻¹).val l j = 0 from h' l j (by omega) (by omega), mul_zero]
  · simp [proj, hi, hl, h i l (by omega) hl]
  · simp [proj, hi, hl]

lemma delta_eq_iff (A B : GeneralLinear d k) :
    delta r A = delta r B ↔ delta r (A⁻¹ * B) = 0 := by
  unfold delta
  rw [sub_left_inj, sub_eq_zero, _root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
  constructor
  · intro e
    simpa only [mul_assoc, ← mul_assoc (A⁻¹).val A.val, Units.inv_mul, one_mul,
      mul_one] using congrArg (fun M => (A⁻¹).val * M * A.val) e.symm
  · intro e
    simpa only [mul_assoc, ← mul_assoc A.val (A⁻¹).val, Units.mul_inv, one_mul,
      mul_one] using congrArg (fun M => A.val * M * (A⁻¹).val) e.symm

/-- The upper right block of the change in projection. -/
def coords (A : GeneralLinear d k) (p : Block d r) : k := delta r A p.val.1 p.val.2

variable {G : Type*} [Group G] (ρ : G →* GeneralLinear d k) (H : Subgroup G)
  (hu : ∀ g (i j : Fin d), r ≤ i.val → j.val < r → ρ g i j = 0)
  (hH : ∀ g, g ∈ H ↔ ∀ i j : Fin d, i.val < r → r ≤ j.val → ρ g i j = 0)
  (hs : ∀ x : Block d r → k, ∃ g, ρ g = shear r x)

include hu hH in
lemma coords_eq_iff (a b : G) :
    coords r (ρ a) = coords r (ρ b) ↔ (a : G ⧸ H) = b := by
  rw [QuotientGroup.eq, hH, ← delta_zero_iff r _ (hu _), map_mul, map_inv, ← delta_eq_iff]
  constructor
  · intro e
    have aux (g : G) (i j : Fin d) (h : ¬ (i.val < r ∧ r ≤ j.val)) :
        delta r (ρ g) i j = 0 :=
      delta_outside r _ (hu g) (by rw [← map_inv]; exact hu _) i j h
    ext i j
    by_cases h : i.val < r ∧ r ≤ j.val
    · exact congrFun e ⟨(i,j),h⟩
    · rw [aux a i j h, aux b i j h]
  · intro e
    funext p
    rw [coords, coords, e]

include hu hH hs in
/-- When all shears occur, the coset space for vanishing upper right block is
parametrized by arbitrary rectangular matrices. -/
def quotientEquiv : (G ⧸ H) ≃ (Block d r → k) := by
  let f : G ⧸ H → Block d r → k := fun a => coords r (ρ a.out)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b e
    simpa only [Quotient.out_eq] using (coords_eq_iff r ρ H hu hH a.out b.out).mp e
  · intro x
    obtain ⟨g, hg⟩ := hs x
    refine ⟨g, ((coords_eq_iff r ρ H hu hH _ g).mpr (Quotient.out_eq _)).trans ?_⟩
    rw [hg]
    funext p
    simp [coords, delta_shear, rectangle, p.property]

include hu hH hs in
theorem index_eq [Finite k] : H.index = Nat.card k ^ Nat.card (Block d r) := by
  rw [Subgroup.index_eq_card, Nat.card_congr (quotientEquiv r ρ H hu hH hs), Nat.card_fun]

end Langlands.GeneralLinear.CartanBlock
