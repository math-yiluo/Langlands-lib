import Langlands.Endoscopy.Real.ProductRealChamber
import Mathlib.LinearAlgebra.Vandermonde

/-! # The compact Cartan denominator as a Vandermonde determinant -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

variable {s : Shape} {k : s.I → ℕ}

def traceCoord (u : ℂˣ) : ℂ := (u : ℂ) + (u⁻¹ : ℂˣ).val

def skew (u : ℂˣ) : ℂ := (u : ℂ) - (u⁻¹ : ℂˣ).val

def denominator (t : Coordinates s) : ℂ :=
  (∏ j, skew (t j) ^ (s.NO % 2)) * (Matrix.vandermonde (traceCoord ∘ t)).det

theorem pair (u v : ℂˣ) :
    (u : ℂ) * ((1 - (u⁻¹ * v : ℂˣ).val) * (1 - ((u * v)⁻¹ : ℂˣ).val)) =
      traceCoord u - traceCoord v := by
  simp only [traceCoord, Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem long (u : ℂˣ) : (u : ℂ) * (1 - (u⁻¹ : ℂˣ).val ^ 2) = skew u := by
  simp only [skew, Units.val_inv_eq_inv_val]
  field_simp

theorem denominator_eq (t : Coordinates s) :
    denominator t = (∏ j, (t j : ℂ) ^ (j.val + s.NO % 2)) * roots t := by
  have hv : (Matrix.vandermonde (traceCoord ∘ t)).det =
      ∏ j, ∏ i ∈ Finset.Iio j, (traceCoord (t j) - traceCoord (t i)) := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_comm' (fun i j => by simp)
  rw [denominator, hv, roots, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [add_comm j.val, pow_add, mul_mul_mul_comm ((t j : ℂ) ^ (s.NO % 2)),
    ← mul_pow, long, ← Fin.card_Iio j, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  simp only [pair]

def flips (w : Move s) : ℂ := ∏ j, if w.2 j then -1 else 1

def orientation (w : Move s) : ℂ := flips w ^ (s.NO % 2) * (w.1.sign : ℤ)

theorem orientation_ne (w : Move s) : orientation w ≠ 0 := by
  unfold orientation flips
  refine mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr ?_)) ?_
  · intro j _; split <;> simp
  · exact_mod_cast w.1.sign.ne_zero

theorem denominator_act (w : Move s) (t : Coordinates s) :
    denominator (act w t) = orientation w * denominator t := by
  have hv : Matrix.vandermonde (traceCoord ∘ act w t) =
      (Matrix.vandermonde (traceCoord ∘ t)).submatrix w.1 id := by
    ext i j
    simp only [Matrix.vandermonde_apply, Matrix.submatrix_apply, id, Function.comp_apply]
    unfold traceCoord act
    split <;> simp [add_comm]
  have hs (j : Index s) : skew (act w t j) = (if w.2 j then -1 else 1 : ℂ) * skew (t (w.1 j)) := by
    unfold skew act
    split <;> simp
  rw [denominator, hv, Matrix.det_permute, denominator, orientation, mul_mul_mul_comm
    (flips w ^ (s.NO % 2))]
  simp only [hs, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
  rw [Equiv.prod_comp w.1 (fun j => skew (t j)), flips]

theorem denominator_ne {t : Coordinates s} (ht : Regular t) (w : Move s) :
    denominator (act w t) ≠ 0 := by
  rw [denominator_eq]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (Units.ne_zero _)) (ht.2 w)

/-- The common denominator leaves a sum of parameter monomials with the
transformation signs absorbed in the coefficients. -/
theorem Chamber.expansion_mul (C : Chamber s k) (c : Move s → ℂ) {t : Coordinates s}
    (ht : Regular t) :
    expansion C.place k c t * denominator t =
      ∑ w, c w / orientation w * ∏ j, (act w t j : ℂ) ^ C.weight j := by
  rw [expansion, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hd := denominator_act w t
  rw [denominator_eq (act w t)] at hd
  have hn := orientation_ne w
  have hr := ht.2 w
  have hp : ∏ j, (act w t j : ℂ) ^ (j.val + s.NO % 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (Units.ne_zero _)
  rw [numerator, C.product, Units.val_div_eq_div_val]
  simp only [Units.coe_prod, Units.val_pow_eq_pow_val]
  field_simp
  linear_combination -c w * (∏ j, (act w t j : ℂ) ^ C.weight j) * hd

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
