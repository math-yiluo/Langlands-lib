import Langlands.Endoscopy.Real.MixedUnitaryFactors
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! Both matching classes for two circles, with arbitrary angular exponents. -/
noncomputable section
namespace Langlands.Endoscopy.Real.MixedUnitary
open Complex
open scoped ComplexConjugate Matrix

/-- Use the real torus representative itself as reference. -/
def binaryEntries (e f : ℤ) (x y : ℂ) : Entries where
  eps := -I
  Inew := 1
  II := rootII (-(x ^ 2)) (-(y ^ 2))
  IIIinv := (-I * x) ^ (e - 1) * (I * y) ^ (f + 1)
  IV := rootIV (-(x ^ 2)) (-(y ^ 2))
  jac := 4
  fullRatio := 4 * rootIV (-(x ^ 2)) (-(y ^ 2)) ^ 2

def binaryTerm (l h e f : ℤ) (x y : ℂ) : ℂ :=
  (binaryEntries e f x y).pullback * (-I * x) ^ l * (I * y) ^ h

private theorem ne_zero_of_unit {x : ℂ} (hx : ‖x‖ = 1) : x ≠ 0 := by
  rintro rfl
  simp at hx

private theorem root_ratio {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x^2 ≠ y^2) :
    rootII (-(x ^ 2)) (-(y ^ 2)) / rootIV (-(x ^ 2)) (-(y ^ 2)) =
      -I * x ^ 2 / (x ^ 2 - y ^ 2) := by
  have x0 := ne_zero_of_unit hx
  have y0 := ne_zero_of_unit hy
  have hd := sub_ne_zero.mpr hxy
  have hm : x ^ 2 / y ^ 2 - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h => hxy ((div_eq_one_iff_eq (pow_ne_zero 2 y0)).mp h))
  unfold rootII rootIV angular
  rw [neg_div_neg_eq, norm_div, norm_neg, norm_I, div_one, div_div,
      ← sq, ← Complex.mul_conj', map_sub, map_div₀, map_pow,
      map_pow, map_one, ← Complex.inv_eq_conj hx, ← Complex.inv_eq_conj hy]
  rw [inv_pow, inv_pow, inv_div_inv, div_sub_one (pow_ne_zero 2 x0),
      ← neg_sub (x ^ 2), div_neg, div_eq_mul_inv _ I, Complex.inv_I]
  field_simp

private theorem cancel_measures (u v w : ℂ) :
    -I * (1 : ℂ)⁻¹ * u * w * v * 4 / (4 * v ^ 2) = -I * (u / v) * w := by
  by_cases hv : v = 0
  · simp [hv]
  field_simp

theorem binaryTerm_eq (l h e f : ℤ) {x y : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ^ 2 ≠ y ^ 2) :
    binaryTerm l h e f x y =
      (-I) ^ (l + e - (h + f)) * (x * y) * (x ^ (l + e) * y ^ (h + f)) / (x^2 - y^2) := by
  have x0 := ne_zero_of_unit hx
  have y0 := ne_zero_of_unit hy
  have i0 := I_ne_zero
  have a0 := mul_ne_zero (neg_ne_zero.mpr i0) x0
  have b0 := mul_ne_zero i0 y0
  have hd := sub_ne_zero.mpr hxy
  unfold binaryTerm Entries.pullback Entries.artin
  dsimp only [binaryEntries]
  rw [cancel_measures, root_ratio hx hy hxy, zpow_sub₀ a0, zpow_add₀ b0,
    zpow_one, zpow_one, zpow_sub₀ (neg_ne_zero.mpr i0), div_eq_mul_inv ((-I) ^ (l + e)),
    ← inv_zpow, inv_neg, inv_I, neg_neg, mul_zpow, mul_zpow, mul_zpow, mul_zpow,
    zpow_add₀ x0, zpow_add₀ y0, zpow_add₀ (neg_ne_zero.mpr i0), zpow_add₀ i0]
  field_simp
  simp [I_sq]

theorem binaryEntries_absolute (d : Datum 1 1) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Absolute d ![x, y] (liftTuple ![x, y]) (binaryEntries d.e d.f x y) := by
  have x0 := ne_zero_of_unit hx
  have y0 := ne_zero_of_unit hy
  have h0 : liftTuple ![x, y] 0 = -I * x := by
    norm_num [liftTuple, jDiag, twiceRho, div_eq_mul_inv, inv_I, mul_comm]
  have h1 : liftTuple ![x, y] 1 = I * y := by
    norm_num [liftTuple, jDiag, twiceRho, div_eq_mul_inv, inv_I, mul_comm]
  have d0 : defect d 0 = d.e - 1 := by
    change defect d (Fin.castAdd 1 (0 : Fin 1)) = _
    rw [defect, Fin.append_left, Nat.cast_one]
  have d1 : defect d 1 = d.f + 1 := by
    change defect d (Fin.natAdd 1 (0 : Fin 1)) = _
    rw [defect, Fin.append_right, Nat.cast_one]
  have he : epsilon 1 1 = -I := by norm_num [epsilon, inv_I]
  have hI : splitting d = 1 := by
    unfold splitting minusProduct
    rw [Fin.prod_univ_two]
    norm_num [jDiag, twiceRho, inv_I, I_mul_I]
  have hIII : invIII d (liftTuple ![x, y]) (liftTuple ![x, y]) =
      (-I * x) ^ (d.e - 1) * (I * y) ^ (d.f + 1) := by
    unfold invIII minusProduct
    rw [Fin.prod_univ_two, Fin.prod_univ_two, d0, d1, h0, h1]
    dsimp only
    rw [h0, h1, div_self (mul_ne_zero I_ne_zero y0),
      div_self (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) x0)]
    simp
  have hc (F : ℂ → ℂ → ℂ) :
      cross 1 1 F (normTuple ![x, y]) = F (-(x ^ 2)) (-(y ^ 2)) := by
    rw [cross, Fin.prod_univ_one, Fin.prod_univ_one]
    change F (normTuple ![x, y] 0) (normTuple ![x, y] 1) = _
    norm_num [normTuple]
  refine ⟨?_, he.symm, hI.symm, (hc rootII).symm, hIII.symm, (hc rootIV).symm, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [h0, h1, normTuple, mul_pow, I_sq]
  · norm_num [binaryEntries]
  · norm_num [binaryEntries]

theorem closed_pair (p q : ℤ) (x y : ℂ) :
    closed ![p,q] ![x,y] =
      (-I) ^ (p - q) * (x*y) * (x ^ p * y ^ q - x ^ q * y ^ p) / (x^2 - y^2) := by
  norm_num [closed, phase, twiceRho, twiceR, alternant, Fin.sum_univ_two,
    Fin.prod_univ_two, Matrix.det_fin_two, sub_eq_add_neg]

private theorem closed_swap (p q : ℤ) (ho : Odd (p - q)) (x y : ℂ) :
    closed ![p,q] ![x,y] = closed ![q,p] ![x,y] := by
  rw [closed_pair, closed_pair, ← neg_sub p q, zpow_neg, ← inv_zpow, inv_neg, inv_I,
    neg_neg, ho.neg_zpow]
  ring

theorem binary_sum (l h e f : ℤ) (ho : Odd (l + e - (h + f))) {x y : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ^ 2 ≠ y ^ 2) :
    binaryTerm l h e f x y + binaryTerm l h e f y x =
      closed ![max (l + e) (h + f), min (l + e) (h + f)] ![x,y] := by
  have hu : binaryTerm l h e f x y + binaryTerm l h e f y x =
      closed ![l + e, h + f] ![x,y] := by
    rw [binaryTerm_eq l h e f hx hy hxy, binaryTerm_eq l h e f hy hx hxy.symm,
      closed_pair, ← neg_sub (x ^ 2) (y ^ 2), div_neg]
    ring
  rw [hu]
  rcases le_total (l + e) (h + f) with hle | hle
  · rw [max_eq_right hle, min_eq_left hle]
    exact closed_swap _ _ ho _ _
  · rw [max_eq_left hle, min_eq_right hle]

def BinaryStatement : Prop :=
  ∀ (d : Datum 1 1) (x y : ℂ), ‖x‖ = 1 → ‖y‖ = 1 → x ^ 2 ≠ y ^ 2 →
    Absolute d ![x,y] (liftTuple ![x,y]) (binaryEntries d.e d.f x y) ∧
    Absolute d ![y,x] (liftTuple ![y,x]) (binaryEntries d.e d.f y x) ∧
    binaryTerm (d.l 0) (d.h 0) d.e d.f x y + binaryTerm (d.l 0) (d.h 0) d.e d.f y x =
      closed ![max (d.l 0 + d.e) (d.h 0 + d.f), min (d.l 0 + d.e) (d.h 0 + d.f)] ![x,y]

theorem binary_calculation : BinaryStatement := by
  intro d x y hx hy hxy
  refine ⟨binaryEntries_absolute d hx hy, binaryEntries_absolute d hy hx,
    binary_sum _ _ _ _ ?_ hx hy hxy⟩
  obtain ⟨r, hr⟩ := d.left.2.2 0
  obtain ⟨s, hs⟩ := d.right.2.2 0
  obtain ⟨k, hk⟩ := d.mixed
  exact ⟨r - s + k, by omega⟩

end Langlands.Endoscopy.Real.MixedUnitary
