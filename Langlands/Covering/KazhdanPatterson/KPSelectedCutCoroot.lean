import Langlands.Covering.KazhdanPatterson.KPSelectedCutCoordinates
import Langlands.Covering.KazhdanPatterson.KPSimpleCorootPowerCovariance

/-! # Power classes and weights of the inverse coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField Set
open Langlands.GaloisCohomology (UnitsModPow)
open Langlands.Global.IdeleAbsoluteValue (full full_pos)
open WeilHilbertSymbol (kpSimpleCorootWeight kpSimpleCorootWeight_apply)
open scoped Classical NNReal

universe u

variable {K : Type u} [Field K] [NumberField K] (S : Finset (Langlands.Global.FinitePlace K))

local notation "I" => KPSelectedProductIndex S
local notation "F" => KPSelectedProductCompletion S
local notation "e" => _root_.IdeleGroup.equivAdeleRingUnits (K := K)

private theorem kpSelectedInverseUnit_class {M : Type u} [NormedField M] {n : ℕ}
    {a : Option Mˣ} {x : M} (hx : x ∈ kpSelectedCutRegion n a) :
    (kpSelectedInverseUnit a x : UnitsModPow M n) = (a.getD 1)⁻¹ := by
  cases a with
  | none => simp [kpSelectedInverseUnit]
  | some b =>
    have ht : x ∈ kpNormPowerTail n b := hx
    let c := Units.mk0 x (kpNormPowerTail_coord_ne_zero ht)
    have hc : (c : UnitsModPow M n) = b :=
      (units_mem_powerClassSet_iff c b).mp ht.2
    rw [kpSelectedInverseUnit_some b (kpNormPowerTail_coord_ne_zero ht)]
    exact congrArg Inv.inv hc

/-- Inverse-coordinate idèles are constant modulo powers on each rectangle. -/
theorem kpSelectedRectangleIdele_eq_pow_mul {n : ℕ} {a : ∀ j : I, Option (F j)ˣ}
    {x : ∀ j : I, F j} (hx : x ∈ kpSelectedCutRectangle S n a) :
    ∃ b : _root_.IdeleGroup K,
      (kpSelectedPlaceIdele S (kpSelectedRectangleInverseUnits S a x) : _root_.IdeleGroup K) =
        b ^ n * (kpSelectedPlaceIdele S (kpSelectedRectangleRepresentativeUnits S a) :
          _root_.IdeleGroup K) := by
  refine kpSelectedPlaceIdele_eq_pow_mul S (n := n)
    (a := kpSelectedRectangleInverseUnits S a x)
    (b := kpSelectedRectangleRepresentativeUnits S a) ?_
  exact Prod.ext (funext fun w => kpSelectedInverseUnit_class (hx (.inl w) (mem_univ _)))
    (funext fun v => kpSelectedInverseUnit_class (hx (.inr v) (mem_univ _)))

private theorem kpSelectedProductIdele_norm (b : ∀ j : I, (F j)ˣ) :
    ((full K (e (kpSelectedPlaceIdele S (kpSelectedProductUnits S b) :
      _root_.IdeleGroup K)) : ℝ≥0) : ℝ) =
      ∏ j : I, ‖(b j : F j)‖ ^ kpSelectedNormDegree S j := by
  rw [kpSelectedPlaceIdele_norm, Fintype.prod_sum_type]
  simp only [kpSelectedProductUnits, kpSelectedNormDegree, Real.rpow_one, Real.rpow_natCast]
  rfl

/-- On a rectangle, the product density is the indicated power of the idelic norm
of the inverse coordinates. -/
theorem kpSelectedRectangleDensity_eq_norm_rpow {n : ℕ} {a : ∀ j : I, Option (F j)ˣ}
    {x : ∀ j : I, F j} (hx : x ∈ kpSelectedCutRectangle S n a) (t : ℝ) :
    (kpSelectedRectangleDensity S t a x : ℝ) =
      (((full K (e (kpSelectedPlaceIdele S
        (kpSelectedRectangleInverseUnits S a x) : _root_.IdeleGroup K)) : ℝ≥0) : ℝ) ^
        (1 + t)) := by
  rw [kpSelectedRectangleInverseUnits, kpSelectedProductIdele_norm, kpSelectedRectangleDensity,
    NNReal.coe_prod, ← Real.finsetProd_rpow _ _ (by intros; positivity)]
  refine Finset.prod_congr rfl fun j _ => ?_
  let d := kpSelectedNormDegree S j
  have hxj : x j ∈ kpSelectedCutRegion n (a j) := hx j (mem_univ j)
  cases h : a j with
  | none => simp [kpSelectedCutDensity, kpSelectedInverseUnit]
  | some b =>
    rw [h] at hxj
    have ht : x j ∈ kpNormPowerTail n b := hxj
    rw [kpSelectedCutDensity, Real.coe_toNNReal _ (Real.rpow_nonneg (norm_nonneg _) _),
      kpSelectedInverseUnit_some b (kpNormPowerTail_coord_ne_zero ht), Units.val_inv_eq_inv_val,
      Units.val_mk0, norm_inv, ← Real.rpow_mul (inv_nonneg.mpr (norm_nonneg (x j))),
      Real.inv_rpow (norm_nonneg (x j)), ← Real.rpow_neg (norm_nonneg (x j))]
    change ‖x j‖ ^ (-d - d * t) = ‖x j‖ ^ (-(d * (1 + t)))
    congr 1
    ring

/-- The extracted weight at the real specialization is the real product density.
For a complex parameter its absolute value is the density at the scaled real part. -/
def KPSelectedCutCorootStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (a : ∀ j : I, Option (F j)ˣ) (x : ∀ j : I, F j),
    x ∈ kpSelectedCutRectangle S n a →
    let b := e (kpSelectedPlaceIdele S (kpSelectedRectangleInverseUnits S a x) : _root_.IdeleGroup K)
    (∀ t : ℝ, (kpSimpleCorootWeight (n := n) ((n : ℂ) * (t : ℂ)) b : ℂ) =
      ((kpSelectedRectangleDensity S t a x : ℝ) : ℂ)) ∧
    ∀ z : ℂ, ‖(kpSimpleCorootWeight (n := n) z b : ℂ)‖ =
      (kpSelectedRectangleDensity S (z.re / (n : ℝ)) a x : ℝ)

theorem kpSelectedCutCoroot : KPSelectedCutCorootStatement S := by
  intro n _ a x hx b
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hb := full_pos K b
  constructor
  · intro t
    rw [kpSimpleCorootWeight_apply, mul_comm (n : ℂ), mul_div_cancel_right₀ _ hn,
      kpSelectedRectangleDensity_eq_norm_rpow S hx, Complex.ofReal_cpow hb.le]
    push_cast
    rfl
  · intro z
    rw [kpSimpleCorootWeight_apply, Complex.norm_cpow_eq_rpow_re_of_pos hb,
      kpSelectedRectangleDensity_eq_norm_rpow S hx, Complex.add_re, Complex.one_re]
    congr 2
    rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← div_eq_mul_inv]

end Langlands.KazhdanPatterson
