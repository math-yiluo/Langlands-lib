import Langlands.Representation.Aubert.SignedCutComplex
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Basic

/-! # Signed faces of the complex indexed by removed roots -/

noncomputable section
open Finset
universe uI uJ

namespace Langlands.Aubert.CutComplex

variable {ι : Type uI} {κ : Type uJ} [LinearOrder κ]
  [Fintype ι] [Fintype κ] (e : ι ↪ κ)

/-- The face with every root outside the image of `e` already removed. -/
def face (s : Finset ι) : Finset κ := (univ \ univ.map e) ∪ s.map e

private theorem face_disjoint (s : Finset ι) : Disjoint (univ \ univ.map e) (s.map e) := by
  rw [disjoint_left]
  intro x hx hx'
  exact (mem_sdiff.mp hx).2 (map_subset_map.mpr (subset_univ s) hx')

@[simp] theorem mem_face (i : ι) (s : Finset ι) : e i ∈ face e s ↔ i ∈ s := by
  simp [face, mem_map']

theorem face_injective : Function.Injective (face e) := by
  intro s t h
  ext i
  rw [← mem_face e i s, h, mem_face]

theorem face_mono : Monotone (face e) :=
  fun _ _ h => union_subset_union (Subset.refl _) (map_subset_map.mpr h)

variable [LinearOrder ι]

theorem face_insert (s : Finset ι) (i : ι) : face e (insert i s) = insert (e i) (face e s) := by
  simp [face, map_insert, union_insert]

theorem face_compl (s : Finset ι) : univ \ face e s = (univ \ s).map e := by
  rw [face, map_sdiff]
  ext i
  simp only [mem_sdiff, mem_union, mem_univ, true_and, not_or, not_not]

omit [LinearOrder ι] in
theorem face_card (s : Finset ι) :
    (face e s).card = (Fintype.card κ - Fintype.card ι) + s.card := by
  rw [face, card_union_of_disjoint (face_disjoint e s), card_sdiff_of_subset (subset_univ _),
    card_map, card_map, card_univ, card_univ]

/-- The sign of reordering the embedded wedge and inserting all exterior roots. -/
def faceSign (s : Finset ι) : ℂ :=
  (∏ x ∈ s, ∏ y ∈ s, if x < y ∧ e y < e x then (-1 : ℂ) else 1) *
    ∏ i ∈ s, sign (univ \ univ.map e) (e i)

theorem faceSign_ne_zero (s : Finset ι) : faceSign e s ≠ 0 := by
  unfold faceSign sign
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun x _ => prod_ne_zero_iff.mpr fun y _ => ?_)
    (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by simp))
  split <;> simp

private theorem sign_product {α : Type*} [LinearOrder α] (s : Finset α) (i : α) :
    sign s i = ∏ j ∈ s, if j < i then (-1 : ℂ) else 1 := by
  rw [sign, position, ← prod_const, prod_filter]

omit [Fintype ι] in
private theorem incident_product (s : Finset ι) (i : ι) (hi : i ∈ s)
    (f : ι → ι → ℂ) (hf : f i i = 1) :
    (∏ x ∈ s, ∏ y ∈ s, f x y) =
      (∏ x ∈ s.erase i, ∏ y ∈ s.erase i, f x y) * ∏ j ∈ s, (f j i * f i j) := by
  have he (x : ι) : (∏ y ∈ s, f x y) = (∏ y ∈ s.erase i, f x y) * f x i :=
    (prod_erase_mul s _ hi).symm
  rw [← prod_erase_mul s (fun x => ∏ y ∈ s, f x y) hi,
    prod_congr (s₁ := s.erase i) rfl (fun x _ => he x), prod_mul_distrib, prod_mul_distrib,
    ← prod_erase_mul s (fun x => f x i) hi, hf, mul_one, mul_assoc]

omit [Fintype ι] [Fintype κ] in
private theorem inversion_pair (i j : ι) :
    ((if j < i ∧ e i < e j then (-1 : ℂ) else 1) *
      (if i < j ∧ e j < e i then (-1 : ℂ) else 1)) * (if j < i then (-1 : ℂ) else 1) =
      if e j < e i then (-1 : ℂ) else 1 := by
  rcases lt_trichotomy j i with hj | rfl | hj
  · rcases lt_or_gt_of_ne (e.injective.ne hj.ne) with h | h <;> simp [hj, hj.not_gt, h, h.not_gt]
  · simp
  · rcases lt_or_gt_of_ne (e.injective.ne hj.ne) with h | h <;> simp [hj, hj.not_gt, h, h.not_gt]

/-- The orientation coefficients intertwine the insertion signs for an arbitrary
embedding of the two sets of simple roots. -/
theorem faceSign_mul_sign (s : Finset ι) (i : ι) (hi : i ∈ s) :
    faceSign e s * sign s i = sign (face e s) (e i) * faceSign e (s.erase i) := by
  have hsign : sign (face e s) (e i) = sign (univ \ univ.map e) (e i) * sign (s.map e) (e i) := by
    simp only [sign_product, face, prod_union (face_disjoint e s)]
  let f := fun x y => if x < y ∧ e y < e x then (-1 : ℂ) else 1
  have hprod : (∏ j ∈ s, f j i * f i j) * sign s i = sign (s.map e) (e i) := by
    rw [sign_product, sign_product, prod_map, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => inversion_pair e i j
  rw [hsign, ← hprod, faceSign, faceSign, incident_product s i hi f (by simp [f]),
    ← prod_erase_mul s (fun x => sign (univ \ univ.map e) (e x)) hi]
  ac_rfl

theorem faceSign_insert (s : Finset ι) (i : ι) (hi : i ∉ s) :
    sign (insert i s) i * faceSign e (insert i s) =
      faceSign e s * sign (insert (e i) (face e s)) (e i) := by
  rw [mul_comm, faceSign_mul_sign e _ _ (mem_insert_self i s), face_insert, erase_insert hi, mul_comm]

end Langlands.Aubert.CutComplex
