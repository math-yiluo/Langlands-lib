import Langlands.LocalField.FiniteExtension
import Langlands.LocalField.LaurentNormalization
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.Algebra.Star.Basic
import Mathlib.RingTheory.Norm.Basic

/-! # A quadratic extension of the two-element Laurent-series field -/

noncomputable section

open scoped ValuativeRel

namespace Langlands.LocalField.Laurent.ZModTwo.WildQuadratic

attribute [local instance] Laurent.valuativeRel

/-- The order-one element given by the Laurent-series variable. -/
abbrev parameter : carrier := (PowerSeries.X : PowerSeries (ZMod 2))

/-- The quadratic algebra with generator satisfying `ω² + X ω + X = 0`. -/
abbrev Extension := QuadraticAlgebra carrier (-parameter) (-parameter)

/-- The field norm expression has the smaller of the two distinct possible
leading orders, from the square of the constant coordinate and `X` times
the square of the other coordinate. -/
theorem ord_quadraticNorm (z : Extension) :
    FML.ord carrier z.norm =
      min (FML.ord carrier z.re + FML.ord carrier z.re)
        (1 + FML.ord carrier z.im + FML.ord carrier z.im) := by
  obtain ⟨a, b⟩ := z
  have hParameter : FML.ord carrier parameter = 1 := ord_X
  change FML.ord carrier (a * a + (-parameter) * a * b - (-parameter) * b * b) = _
  simp only [neg_mul, sub_neg_eq_add]
  rw [add_assoc]
  change FML.ord carrier (a * a + (-(parameter * a * b) + parameter * b * b)) =
    min (FML.ord carrier a + FML.ord carrier a) (1 + FML.ord carrier b + FML.ord carrier b)
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff carrier).mpr ha)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff carrier).mpr hb)
  have hSquare : FML.ord carrier (a * a) = ((m + m : ℤ) : WithTop ℤ) := by
    rw [FML.ord_mul, ← hm, ← WithTop.coe_add]
  have hCross : FML.ord carrier (-(parameter * a * b)) = ((1 + m + n : ℤ) : WithTop ℤ) := by
    rw [FML.ord_neg, FML.ord_mul, FML.ord_mul, hParameter, ← hm, ← hn]
    norm_cast
  have hOther : FML.ord carrier (parameter * b * b) = ((1 + n + n : ℤ) : WithTop ℤ) := by
    rw [FML.ord_mul, FML.ord_mul, hParameter, ← hn]
    norm_cast
  rw [← FML.ord_mul carrier a a, show
    1 + FML.ord carrier b + FML.ord carrier b = FML.ord carrier (parameter * b * b) by
      simp]
  by_cases h : m ≤ n
  · have hLt : FML.ord carrier (a * a) <
      min (FML.ord carrier (-(parameter * a * b))) (FML.ord carrier (parameter * b * b)) := by
      rw [hSquare, hCross, hOther, lt_min_iff]
      exact ⟨WithTop.coe_lt_coe.mpr (by omega), WithTop.coe_lt_coe.mpr (by omega)⟩
    rw [(FML.ord carrier).map_add_eq_of_lt_left
      (hLt.trans_le (FML.ord_add carrier _ _)), min_eq_left (lt_min_iff.mp hLt).2.le]
  · rw [← add_assoc]
    have hLt : FML.ord carrier (parameter * b * b) <
      min (FML.ord carrier (a * a)) (FML.ord carrier (-(parameter * a * b))) := by
      rw [hSquare, hCross, hOther, lt_min_iff]
      exact ⟨WithTop.coe_lt_coe.mpr (by omega), WithTop.coe_lt_coe.mpr (by omega)⟩
    rw [(FML.ord carrier).map_add_eq_of_lt_right
      (hLt.trans_le (FML.ord_add carrier _ _)), min_eq_right (lt_min_iff.mp hLt).1.le]

private theorem polynomial_has_no_root (r : carrier) :
    r ^ 2 ≠ -parameter + (-parameter) * r := by
  intro h
  let z : Extension := ⟨-r, 1⟩
  have hNorm : z.norm = 0 := by
    rw [QuadraticAlgebra.norm_def]
    change -r * -r + (-parameter) * -r * 1 - (-parameter) * 1 * 1 = 0
    linear_combination h
  have hOrd := ord_quadraticNorm z
  rw [hNorm, FML.ord_zero] at hOrd
  change (⊤ : WithTop ℤ) = min _ (1 + FML.ord carrier 1 + FML.ord carrier 1) at hOrd
  have : (⊤ : WithTop ℤ) ≤ 1 := by
    rw [hOrd, FML.ord_one, add_zero, add_zero]
    exact min_le_right _ _
  norm_num at this

instance : Fact (∀ r : carrier, r ^ 2 ≠ -parameter + (-parameter) * r) :=
  ⟨polynomial_has_no_root⟩

/-- The spectral topology on the actual quadratic field. -/
scoped instance : NontriviallyNormedField Extension :=
  FiniteExtension.normedField carrier Extension

/-- The valuative relation of its spectral valuation. -/
scoped instance : ValuativeRel Extension :=
  FiniteExtension.valuativeRel carrier Extension

scoped instance : IsNonarchimedeanLocalField Extension :=
  FiniteExtension.isLocalField carrier Extension

/-- The nonidentity automorphism uses the existing quadratic conjugation. -/
def conjugation : Extension ≃ₐ[carrier] Extension where
  __ := starRingEnd Extension
  invFun := star
  left_inv := star_star
  right_inv := star_star
  commutes' x := by ext <;> simp [starRingEnd_apply]

@[simp] theorem conjugation_apply (z : Extension) : conjugation z = star z := rfl

theorem conjugation_ne_refl : conjugation ≠ AlgEquiv.refl := by
  intro h
  have hω := congrArg (fun c : Extension ≃ₐ[carrier] Extension =>
    (c (QuadraticAlgebra.omega : Extension)).re) h
  simp [QuadraticAlgebra.omega] at hω

/-- The coordinate norm is the determinant norm of the extension field. -/
theorem norm_eq (z : Extension) : Algebra.norm carrier z = z.norm := by
  exact QuadraticAlgebra.det_toLinearMap_eq_norm z

/-- The norm of the generator is the Laurent-series variable. -/
@[simp] theorem norm_omega : (QuadraticAlgebra.omega : Extension).norm = parameter := by
  simp [QuadraticAlgebra.norm_def]

/-! ### Comparison of the spectral norm with the base order -/

section NormComparison

local instance baseNormedField : NontriviallyNormedField carrier :=
  LocalGalois.localNormedField carrier

/-- The squared spectral norm is the base norm of the coordinate norm. -/
theorem norm_sq_eq (z : Extension) : ‖z‖ ^ 2 = ‖z.norm‖ := by
  have hBase : ‖algebraMap carrier Extension z.norm‖ = ‖z.norm‖ :=
    spectralNorm_extends (K := carrier) (L := Extension) z.norm
  have hStar : ‖star z‖ = ‖z‖ :=
    (spectralNorm_eq_of_equiv (K := carrier) (L := Extension) conjugation z).symm
  rw [← hBase, QuadraticAlgebra.algebraMap_norm_eq_mul_star, norm_mul, hStar, sq]

private theorem base_norm_le_iff (x y : carrier) :
    ‖x‖ ≤ ‖y‖ ↔ FML.ord carrier y ≤ FML.ord carrier x := by
  rw [LocalGalois.localNormedField_le, FML.ord_le_ord_iff]
  exact (Valuation.Compatible.vle_iff_le x y).symm

private theorem base_norm_eq_iff (x y : carrier) :
    ‖x‖ = ‖y‖ ↔ FML.ord carrier x = FML.ord carrier y := by
  rw [le_antisymm_iff, le_antisymm_iff, base_norm_le_iff, base_norm_le_iff, and_comm]

private theorem double_nonneg_iff (t : WithTop ℤ) : 0 ≤ t + t ↔ 0 ≤ t := by
  cases t with
  | top => simp
  | coe n => norm_cast; omega

private theorem odd_nonneg_iff (t : WithTop ℤ) : 0 ≤ 1 + t + t ↔ 0 ≤ t := by
  cases t with
  | top => simp
  | coe n => norm_cast; omega

private theorem min_double_odd_eq_zero_iff (s t : WithTop ℤ) :
    min (s + s) (1 + t + t) = 0 ↔ s = 0 ∧ 0 ≤ t := by
  cases s with
  | top =>
    cases t with
    | top => simp
    | coe n =>
      simp only [WithTop.top_add, min_top_left, WithTop.top_ne_zero, false_and, iff_false]
      norm_cast
      omega
  | coe m =>
    cases t with
    | top =>
      simp only [WithTop.add_top, min_top_right, le_top, and_true]
      norm_cast
      omega
    | coe n =>
      norm_cast
      rw [min_def]
      split_ifs <;> omega

/-- Integral elements are exactly those with integral coordinates. -/
theorem norm_le_one_iff (z : Extension) :
    ‖z‖ ≤ 1 ↔ 0 ≤ FML.ord carrier z.re ∧ 0 ≤ FML.ord carrier z.im := by
  have h : ‖z‖ ≤ 1 ↔ ‖z.norm‖ ≤ ‖(1 : carrier)‖ := by
    rw [← norm_sq_eq, norm_one, sq_le_one_iff₀ (norm_nonneg z)]
  rw [h, base_norm_le_iff, FML.ord_one, ord_quadraticNorm, le_min_iff, double_nonneg_iff,
    odd_nonneg_iff]

/-- Integral units are exactly the elements with a unit constant coordinate and an integral
second coordinate. -/
theorem norm_eq_one_iff (z : Extension) :
    ‖z‖ = 1 ↔ FML.ord carrier z.re = 0 ∧ 0 ≤ FML.ord carrier z.im := by
  have h : ‖z‖ = 1 ↔ ‖z.norm‖ = ‖(1 : carrier)‖ := by
    rw [← norm_sq_eq, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]
  rw [h, base_norm_eq_iff, FML.ord_one, ord_quadraticNorm, min_double_odd_eq_zero_iff]

end NormComparison

/-! ### Norms of integral units -/

private instance : CharP carrier 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) carrier).injective 2

private theorem mul_sub_one_mem_maximalIdeal (y : FML.ringOfIntegers carrier) :
    y * (y - 1) ∈ IsLocalRing.maximalIdeal (FML.ringOfIntegers carrier) := by
  rw [← IsLocalRing.residue_eq_zero_iff]
  apply (Laurent.residueEquiv (ZMod 2)).injective
  simp only [map_zero, map_mul, map_sub, map_one]
  generalize Laurent.residueEquiv (ZMod 2) (IsLocalRing.residue _ y) = s
  revert s
  decide

private theorem one_le_of_pos {t : WithTop ℤ} (ht : 0 < t) : 1 ≤ t := by
  cases t with
  | top => simp
  | coe n =>
    norm_cast at ht ⊢

/-- The norm of an integral unit is congruent to one modulo the square of the variable. -/
theorem two_le_ord_norm_sub_one {z : Extension} (hz : ‖z‖ = 1) :
    2 ≤ FML.ord carrier (z.norm - 1) := by
  obtain ⟨ha, hb⟩ := (norm_eq_one_iff z).mp hz
  obtain ⟨a, b⟩ := z
  change FML.ord carrier a = 0 at ha
  change 0 ≤ FML.ord carrier b at hb
  let A : FML.ringOfIntegers carrier := ⟨a, (FML.ord_nonneg_iff_mem_integer carrier a).mp ha.ge⟩
  let B : FML.ringOfIntegers carrier := ⟨b, (FML.ord_nonneg_iff_mem_integer carrier b).mp hb⟩
  have hA : A ∉ IsLocalRing.maximalIdeal (FML.ringOfIntegers carrier) := by
    rw [FML.mem_maximalIdeal_iff_ord_pos]
    change ¬ 0 < FML.ord carrier a
    rw [ha]
    exact lt_irrefl 0
  have hA1 : A - 1 ∈ IsLocalRing.maximalIdeal (FML.ringOfIntegers carrier) :=
    ((IsLocalRing.maximalIdeal.isMaximal _).isPrime.mem_or_mem
      (mul_sub_one_mem_maximalIdeal A)).resolve_left hA
  have hB : B * (B - A) ∈ IsLocalRing.maximalIdeal (FML.ringOfIntegers carrier) := by
    have h := Ideal.sub_mem _ (mul_sub_one_mem_maximalIdeal B)
      (Ideal.mul_mem_left _ B hA1)
    convert h using 1
    ring
  have hA1ord : 1 ≤ FML.ord carrier (a - 1) :=
    one_le_of_pos ((FML.mem_maximalIdeal_iff_ord_pos carrier _).mp hA1)
  have hBord : 1 ≤ FML.ord carrier (b * (b - a)) :=
    one_le_of_pos ((FML.mem_maximalIdeal_iff_ord_pos carrier _).mp hB)
  have hParameter : FML.ord carrier parameter = 1 := ord_X
  have hIdentity : (⟨a, b⟩ : Extension).norm - 1 =
      (a - 1) * (a - 1) + parameter * (b * (b - a)) := by
    rw [QuadraticAlgebra.norm_def]
    change a * a + (-parameter) * a * b - (-parameter) * b * b - 1 = _
    linear_combination (a - 1) * (CharP.cast_eq_zero carrier 2)
  rw [hIdentity]
  refine le_trans ?_ (FML.ord_add carrier _ _)
  rw [FML.ord_mul, FML.ord_mul, hParameter, le_min_iff]
  constructor
  · calc (2 : WithTop ℤ) = 1 + 1 := by norm_num
      _ ≤ _ := add_le_add hA1ord hA1ord
  · calc (2 : WithTop ℤ) = 1 + 1 := by norm_num
      _ ≤ _ := add_le_add le_rfl hBord

end Langlands.LocalField.Laurent.ZModTwo.WildQuadratic
