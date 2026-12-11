import Langlands.BaseChange.Unitary.KottwitzFixedCosetsStatement
import Langlands.BaseChange.Unitary.LangProduct
import Mathlib.Data.Fin.Tuple.Basic

/-! # The cyclic shift twisted by an automorphism, and its Lang maps -/

set_option autoImplicit false

open Langlands.GroupTheory (LangSurjective)

namespace Langlands.BaseChange.Unitary

universe u

variable {K : Type u} [Group K]

/-- Shift a tuple one place towards the start and apply `σ₀` to the coordinate that
wraps around from the start to the end. -/
def cyclicShiftAut (σ₀ : MulAut K) (k : ℕ) : MulAut (Fin (k + 1) → K) where
  toFun a := Fin.snoc (Fin.tail a) (σ₀ (a 0))
  invFun b := Fin.cons (σ₀.symm (b (Fin.last k))) (Fin.init b)
  left_inv a := by
    simp only [Fin.snoc_last, MulEquiv.symm_apply_apply, Fin.init_snoc, Fin.cons_self_tail]
  right_inv b := by
    simp only [Fin.cons_zero, MulEquiv.apply_symm_apply, Fin.tail_cons, Fin.snoc_init_self]
  map_mul' a b := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, Pi.mul_apply, map_mul]
    · simp only [Fin.snoc_castSucc, Fin.tail, Pi.mul_apply]

variable (σ₀ : MulAut K) (k : ℕ)

@[simp] theorem cyclicShiftAut_castSucc (a : Fin (k + 1) → K) (i : Fin k) :
    cyclicShiftAut σ₀ k a i.castSucc = a i.succ := by
  show Fin.snoc (α := fun _ => K) (Fin.tail a) (σ₀ (a 0)) i.castSucc = a i.succ
  rw [Fin.snoc_castSucc]
  rfl

@[simp] theorem cyclicShiftAut_last (a : Fin (k + 1) → K) :
    cyclicShiftAut σ₀ k a (Fin.last k) = σ₀ (a 0) := by
  show Fin.snoc (α := fun _ => K) (Fin.tail a) (σ₀ (a 0)) (Fin.last k) = σ₀ (a 0)
  rw [Fin.snoc_last]

theorem cyclicShiftAut_apply (a : Fin (k + 1) → K) (i : Fin (k + 1)) :
    cyclicShiftAut σ₀ k a i =
      if h : (i : ℕ) < k then a ⟨i + 1, by omega⟩ else σ₀ (a 0) := by
  split_ifs with h
  · obtain ⟨j, rfl⟩ : ∃ j : Fin k, i = j.castSucc := ⟨⟨i, h⟩, rfl⟩
    rw [cyclicShiftAut_castSucc]
    rfl
  · obtain rfl : i = Fin.last k := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    rw [cyclicShiftAut_last]

/-- The iterates of the shift below one full turn. -/
theorem cyclicShiftAut_pow_apply (a : Fin (k + 1) → K) :
    ∀ r : ℕ, ∀ _hr : r ≤ k + 1, ∀ i : Fin (k + 1),
      (cyclicShiftAut σ₀ k ^ r) a i =
        if h : (i : ℕ) + r ≤ k then a ⟨i + r, by omega⟩
        else σ₀ (a ⟨i + r - (k + 1), by have := i.isLt; omega⟩) := by
  intro r
  induction r with
  | zero =>
    intro _ i
    simp only [pow_zero, MulAut.one_apply, add_zero, i.is_le, dite_true]
  | succ r ih =>
    intro hr i
    rw [pow_succ', MulAut.mul_apply, cyclicShiftAut_apply]
    split_ifs with h₁ h₂ h₂
    · rw [ih (by omega)]
      rw [dite_eq_left (by simp only; omega)]
      congr 1
      apply Fin.ext
      simp only
      omega
    · rw [ih (by omega)]
      rw [dite_eq_right (by simp only; omega)]
      congr 2
      apply Fin.ext
      simp only
      omega
    · omega
    · rw [ih (by omega)]
      rw [dite_eq_left (by simp only [Fin.val_zero]; omega)]
      congr 2
      apply Fin.ext
      simp only [Fin.val_zero]
      omega

/-- A full turn of the shift applies `σ₀` in every coordinate. -/
theorem cyclicShiftAut_pow_succ :
    cyclicShiftAut σ₀ k ^ (k + 1) = MulEquiv.piCongrRight fun _ => σ₀ := by
  apply MulEquiv.ext
  intro a
  funext i
  rw [cyclicShiftAut_pow_apply σ₀ k a (k + 1) le_rfl i, dite_eq_right (by omega)]
  change σ₀ _ = σ₀ (a i)
  congr 2
  apply Fin.ext
  simp only
  omega

theorem cyclicShiftAut_pow_mul (m : ℕ) :
    cyclicShiftAut σ₀ k ^ ((k + 1) * m) = MulEquiv.piCongrRight fun _ => σ₀ ^ m := by
  rw [pow_mul, cyclicShiftAut_pow_succ]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, ih]
    apply MulEquiv.ext
    intro a
    rfl

/-- The fixed tuples are the constant tuples with a `σ₀`-fixed value. -/
theorem cyclicShiftAut_eq_self_iff (a : Fin (k + 1) → K) :
    cyclicShiftAut σ₀ k a = a ↔ (∀ i, a i = a 0) ∧ σ₀ (a 0) = a 0 := by
  constructor
  · intro h
    have hstep (i : Fin k) : a i.succ = a i.castSucc := by
      rw [← cyclicShiftAut_castSucc σ₀ k a i, h]
    have hconst : ∀ i : Fin (k + 1), a i = a 0 := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => rw [hstep, ih]
    refine ⟨hconst, ?_⟩
    rw [← cyclicShiftAut_last σ₀ k a, h, hconst]
  · rintro ⟨hconst, hfix⟩
    funext i
    rw [cyclicShiftAut_apply]
    split_ifs
    · rw [hconst, hconst i]
    · rw [hfix, hconst i]

/-- Lang's equation for the shift reduces to Lang's equation for `σ₀` at the ordered
product of the coordinates. -/
theorem langSurjective_cyclicShiftAut (h : LangSurjective σ₀) :
    LangSurjective (cyclicShiftAut σ₀ k) := by
  intro y
  let y' : ℕ → K := fun r => if hr : r < k + 1 then y ⟨r, hr⟩ else 1
  let P : ℕ → K := fun r => Nat.rec (motive := fun _ => K) 1 (fun j acc => acc * y' j) r
  have hP (r : ℕ) : P (r + 1) = P r * y' r := rfl
  obtain ⟨x₀, hx₀⟩ := h (P (k + 1))
  refine ⟨fun i => x₀ * P i, ?_⟩
  funext i
  rw [Pi.mul_apply, Pi.inv_apply, cyclicShiftAut_apply]
  split_ifs with hi
  · change (x₀ * P i)⁻¹ * (x₀ * P (i + 1)) = y i
    rw [hP, mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_assoc _ x₀⁻¹, inv_mul_cancel,
      mul_one, inv_mul_cancel, one_mul]
    simp only [y', dite_eq_left i.isLt]
  · have hik : (i : ℕ) = k := by have := i.isLt; omega
    change (x₀ * P i)⁻¹ * σ₀ (x₀ * P 0) = y i
    have h0 : P 0 = 1 := rfl
    rw [h0, mul_one, mul_inv_rev, mul_assoc, hx₀, hP, hik, ← mul_assoc, inv_mul_cancel,
      one_mul]
    simp only [y', dite_eq_left (Nat.lt_succ_self k)]
    congr 1
    exact Fin.ext hik.symm

/-- Lang's equation for the shift on a product of subgroups preserved by `σ₀`. -/
theorem langSurjective_cyclicShiftAut_restrict (L : Subgroup K)
    (hL : ∀ x, σ₀ x ∈ L ↔ x ∈ L) (h : LangSurjective (restrictAut σ₀ L hL))
    (hL' : ∀ x, cyclicShiftAut σ₀ k x ∈ Subgroup.pi Set.univ (fun _ => L) ↔
      x ∈ Subgroup.pi Set.univ (fun _ => L)) :
    LangSurjective (restrictAut (cyclicShiftAut σ₀ k) (Subgroup.pi Set.univ (fun _ => L)) hL') := by
  intro y
  let e : (Subgroup.pi Set.univ (fun _ : Fin (k + 1) => L)) ≃* (Fin (k + 1) → L) :=
    { toFun := fun x i => ⟨x.val i, x.property i (Set.mem_univ i)⟩
      invFun := fun x => ⟨fun i => (x i).val, fun i _ => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  obtain ⟨x, hx⟩ := langSurjective_cyclicShiftAut (restrictAut σ₀ L hL) k h (e y)
  refine ⟨e.symm x, ?_⟩
  apply e.injective
  rw [← hx]
  funext i
  apply Subtype.ext
  change (x i : K)⁻¹ * cyclicShiftAut σ₀ k (fun j => (x j : K)) i =
    ((x i)⁻¹ * cyclicShiftAut (restrictAut σ₀ L hL) k x i : L)
  rw [cyclicShiftAut_apply, cyclicShiftAut_apply]
  split_ifs <;> rfl

/-- Preservation of a product of subgroups by the shift. -/
theorem cyclicShiftAut_mem_pi_iff (L : Subgroup K) (hL : ∀ x, σ₀ x ∈ L ↔ x ∈ L)
    (x : Fin (k + 1) → K) :
    cyclicShiftAut σ₀ k x ∈ Subgroup.pi Set.univ (fun _ => L) ↔
      x ∈ Subgroup.pi Set.univ (fun _ => L) := by
  simp only [Subgroup.mem_pi, Set.mem_univ, true_imp_iff]
  constructor
  · intro h i
    by_cases hi : (i : ℕ) = 0
    · have := h (Fin.last k)
      rw [cyclicShiftAut_last, hL] at this
      have hi' : i = 0 := Fin.ext hi
      rwa [hi']
    · have hi' : i = (⟨i - 1, by omega⟩ : Fin k).succ := Fin.ext (by simp only [Fin.val_succ]; omega)
      have := h (⟨i - 1, by omega⟩ : Fin k).castSucc
      rwa [cyclicShiftAut_castSucc, ← hi'] at this
  · intro h i
    rw [cyclicShiftAut_apply]
    split_ifs
    · exact h _
    · exact (hL _).mpr (h 0)

end Langlands.BaseChange.Unitary
