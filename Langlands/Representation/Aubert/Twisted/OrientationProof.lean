import Langlands.Representation.Aubert.Twisted.Orientation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.BooleanAlgebra

/-! Permutation of the removed roots commutes with signed insertion. -/

namespace Langlands.Aubert.Twisted

open Finset

universe uI

variable {ι : Type uI} [LinearOrder ι]

private theorem sign_product (s : Finset ι) (i : ι) :
    CutComplex.sign s i = ∏ j ∈ s, if j < i then (-1 : ℂ) else 1 := by
  rw [CutComplex.sign, CutComplex.position, ← prod_const, prod_filter]

private theorem orientationSign_product (a : Equiv.Perm ι) (s : Finset ι) :
    orientationSign a s = ∏ x ∈ s, ∏ y ∈ s,
      if x < y ∧ a y < a x then (-1 : ℂ) else 1 := by
  rw [orientationSign, inversionCount, ← prod_const, prod_filter, prod_product]

/-- Separate the row and column through `i`. Their common diagonal factor is one. -/
private theorem separate_row_column (s : Finset ι) (i : ι) (hi : i ∈ s)
    (f : ι → ι → ℂ) (h : f i i = 1) :
    (∏ x ∈ s, ∏ y ∈ s, f x y) =
      (∏ x ∈ s.erase i, ∏ y ∈ s.erase i, f x y) * ∏ j ∈ s, (f j i * f i j) := by
  have hcol : (∏ x ∈ s.erase i, ∏ y ∈ s, f x y) =
      (∏ x ∈ s.erase i, ∏ y ∈ s.erase i, f x y) * ∏ x ∈ s.erase i, f x i := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun x _ => (prod_erase_mul s (f x) hi).symm
  rw [← prod_erase_mul s (fun x => ∏ y ∈ s, f x y) hi, hcol, prod_mul_distrib,
    ← prod_erase_mul s (fun x => f x i) hi, h, mul_one, mul_assoc]

/-- The two possible inversions involving `i` and `j` convert the original
insertion factor for `j` into the insertion factor for its image. -/
private theorem incident_factors (a : Equiv.Perm ι) (i j : ι) :
    ((if j < i ∧ a i < a j then (-1 : ℂ) else 1) *
      (if i < j ∧ a j < a i then (-1 : ℂ) else 1)) * (if j < i then (-1 : ℂ) else 1) =
      if a j < a i then (-1 : ℂ) else 1 := by
  by_cases h : j = i
  · subst j
    simp
  rcases lt_or_gt_of_ne h with hij | hij <;>
    rcases lt_or_gt_of_ne (a.injective.ne h) with ha | ha <;>
    simp [hij, hij.not_gt, ha, ha.not_gt]

theorem orientationSign_mul_sign (a : Equiv.Perm ι) (s : Finset ι) (i : ι) (hi : i ∈ s) :
    orientationSign a s * CutComplex.sign s i =
      CutComplex.sign (s.map a.toEmbedding) (a i) * orientationSign a (s.erase i) := by
  simp only [orientationSign_product, sign_product, prod_map, Equiv.toEmbedding_apply]
  rw [separate_row_column s i hi
    (fun x y => if x < y ∧ a y < a x then (-1 : ℂ) else 1) (by simp),
    mul_assoc, ← prod_mul_distrib, mul_comm]
  exact congrArg (· * _) (prod_congr rfl fun j _ => incident_factors a i j)

theorem orientationSign_square (a : Equiv.Perm ι) (ha : Function.Involutive a) (s : Finset ι) :
    orientationSign a (s.map a.toEmbedding) * orientationSign a s = 1 := by
  have heq : orientationSign a (s.map a.toEmbedding) = orientationSign a s := by
    simp only [orientationSign_product, prod_map, Equiv.toEmbedding_apply,
      show ∀ x, a (a x) = x from ha]
    rw [prod_comm]
    simp only [and_comm]
  rw [heq, orientationSign, ← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem orientationTransport : OrientationTransportStatement.{uI} := by
  intro ι _ _ a
  refine ⟨fun J => ?_, fun s i hi => ?_, fun ha s z => ?_⟩
  · rw [map_sdiff, map_univ_equiv]
  · have h := orientationSign_mul_sign a s i hi
    refine ⟨map_erase a.toEmbedding s i, h, fun z => ?_⟩
    change orientationSign a s * (CutComplex.sign s i * z) =
      CutComplex.sign (s.map a.toEmbedding) (a i) * (orientationSign a (s.erase i) * z)
    rw [← mul_assoc, h, mul_assoc]
  · change orientationSign a (s.map a.toEmbedding) * (orientationSign a s * z) = z
    rw [← mul_assoc, orientationSign_square a ha, one_mul]

end Langlands.Aubert.Twisted
