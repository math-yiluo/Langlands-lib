import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi

/-! # Inverse powers of a positive affine function on an orthant -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

set_option autoImplicit false

namespace Langlands.Analysis

local notation "ray" => volume.restrict (Ioi (0 : ℝ))

private theorem lintegral_Ioi_rpow {s a : ℝ} (hs : 1 < s) (ha : 0 < a) :
    (∫⁻ y : ℝ in Ioi a, ENNReal.ofReal (y ^ (-s))) =
      ENNReal.ofReal (a ^ (1 - s) / (s - 1)) := by
  have hi := integrableOn_Ioi_rpow_of_lt (neg_lt_neg hs) ha
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi a)] (fun y : ℝ => y ^ (-s)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    exact Real.rpow_nonneg (ha.trans hy).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnonneg,
    integral_Ioi_rpow_of_lt (neg_lt_neg hs) ha,
    show -s + 1 = 1 - s by ring, show 1 - s = -(s - 1) by ring]
  rw [div_neg_eq_neg_div, neg_div, neg_neg]

private theorem lintegral_Ioi_affine_rpow {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 1 < s) :
    (∫⁻ t : ℝ, ENNReal.ofReal ((a + b * t) ^ (-s)) ∂ray) =
      ENNReal.ofReal (a ^ (1 - s) / (b * (s - 1))) := by
  let F (t : ℝ) := a + b * t
  have hFimage : F '' Ioi 0 = Ioi a := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact lt_add_of_pos_right _ (mul_pos hb ht)
    · intro hy
      refine ⟨(y - a) / b, div_pos (sub_pos.mpr hy) hb, ?_⟩
      dsimp [F]
      field_simp
      ring
  have hFderiv (t : ℝ) : HasDerivAt F b t := by
    simpa [F] using ((hasDerivAt_id t).const_mul b).const_add a
  have hFinj : Function.Injective F := by
    intro x y heq
    exact mul_left_cancel₀ hb.ne' (add_left_cancel heq)
  have hchange : (∫⁻ y : ℝ in Ioi a, ENNReal.ofReal (y ^ (-s))) =
      ENNReal.ofReal b * ∫⁻ t : ℝ, ENNReal.ofReal (F t ^ (-s)) ∂ray := by
    rw [← hFimage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun t _ => (hFderiv t).hasDerivWithinAt) hFinj.injOn, abs_of_pos hb,
      lintegral_const_mul _ (by fun_prop)]
  rw [lintegral_Ioi_rpow hs ha] at hchange
  change (∫⁻ t : ℝ, ENNReal.ofReal (F t ^ (-s)) ∂ray) = _
  apply (ENNReal.mul_right_inj ((ENNReal.ofReal_pos.mpr hb).ne') ENNReal.ofReal_ne_top).mp
  rw [← hchange, ← ENNReal.ofReal_mul hb.le]
  congr 1
  field_simp

/-- Lebesgue measure restricted to the open positive orthant. -/
def positiveOrthantMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => ray)

private theorem ae_pos_orthant (n : ℕ) :
    ∀ᵐ x ∂positiveOrthantMeasure n, ∀ i, 0 < x i := by
  unfold positiveOrthantMeasure
  rw [← Measure.restrict_pi_pi (fun _ : Fin n => volume) (fun _ => Ioi (0 : ℝ))]
  filter_upwards [ae_restrict_mem (μ := Measure.pi (fun _ : Fin n => volume))
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with x hx i
  exact hx i (mem_univ i)

/-- The integral of an inverse power of a positive affine function on the positive
orthant, at an exponent strictly larger than its dimension. -/
def AffineOrthantPowerIntegralStatement : Prop :=
  ∀ (n : ℕ) (b : Fin n → ℝ) (a s : ℝ), 0 < a → (∀ i, 0 < b i) → (n : ℝ) < s →
    (∫⁻ x : Fin n → ℝ, ENNReal.ofReal ((a + ∑ i, b i * x i) ^ (-s))
      ∂positiveOrthantMeasure n) =
    ENNReal.ofReal (a ^ ((n : ℝ) - s) /
      ((∏ i, b i) * ∏ i : Fin n, (s - ((i.val : ℝ) + 1))))

theorem affineOrthantPowerIntegral : AffineOrthantPowerIntegralStatement := by
  intro n
  induction n with
  | zero =>
    intro b a s _ _ _
    let : Unique (Fin 0 → ℝ) := Unique.mk' _
    rw [lintegral_unique]
    simp [positiveOrthantMeasure]
  | succ n ih =>
    intro b a s ha hb hs
    let b' (i : Fin n) : ℝ := b i.succ
    let A (x : Fin n → ℝ) : ℝ := a + ∑ i, b' i * x i
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he : MeasurePreserving e (positiveOrthantMeasure (n + 1))
        ((ray).prod (positiveOrthantMeasure n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ray) 0
    let f (x : Fin (n + 1) → ℝ) := ENNReal.ofReal ((a + ∑ i, b i * x i) ^ (-s))
    have hf : Measurable f := by unfold f; fun_prop
    let : SigmaFinite (positiveOrthantMeasure n) := by
      unfold positiveOrthantMeasure
      infer_instance
    change (∫⁻ x, f x ∂positiveOrthantMeasure (n + 1)) = _
    rw [← he.symm.lintegral_comp hf,
      lintegral_prod_symm' (fun z => f (e.symm z)) (hf.comp e.symm.measurable)]
    have hintegrand (t : ℝ) (x : Fin n → ℝ) :
        f (e.symm (t, x)) = ENNReal.ofReal ((A x + b 0 * t) ^ (-s)) := by
      have heq : e.symm (t, x) = Fin.cons t x := by
        dsimp only [e]
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
        exact Fin.insertNth_zero' t x
      rw [heq]
      dsimp [f, A, b']
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      congr 2
      ring
    have hsn : (n : ℝ) < s - 1 := by push_cast at hs; linarith
    have hs₁ : 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd : 0 < b 0 * (s - 1) := mul_pos (hb 0) (sub_pos.mpr hs₁)
    let c := (b 0 * (s - 1))⁻¹
    have hc : 0 ≤ c := (inv_nonneg.mpr hd.le)
    have hinner : ∀ᵐ x ∂positiveOrthantMeasure n, (∫⁻ t : ℝ, f (e.symm (t, x)) ∂ray) =
        ENNReal.ofReal c * ENNReal.ofReal (A x ^ (-(s - 1))) := by
      filter_upwards [ae_pos_orthant n] with x hx
      simp_rw [hintegrand]
      have hAx : 0 < A x := add_pos_of_pos_of_nonneg ha
        (Finset.sum_nonneg fun i _ => mul_nonneg (hb i.succ).le (hx i).le)
      rw [lintegral_Ioi_affine_rpow hAx (hb 0) hs₁, ← ENNReal.ofReal_mul hc]
      congr 1
      rw [show -(s - 1) = 1 - s by ring, div_eq_mul_inv, mul_comm]
    rw [lintegral_congr_ae hinner, lintegral_const_mul _ (by unfold A; fun_prop),
      ih b' a (s - 1) ha (fun i => hb i.succ) hsn, ← ENNReal.ofReal_mul hc]
    congr 1
    push_cast
    rw [Fin.prod_univ_succ b, Fin.prod_univ_succ (fun i : Fin (n + 1) => s - ((i.val : ℝ) + 1))]
    have hprod :
        (∏ i : Fin n, (s - 1 - ((i.val : ℝ) + 1))) =
          ∏ i : Fin n, (s - (((i.succ).val : ℝ) + 1)) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [hprod]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add]
    rw [show (n : ℝ) - (s - 1) = (n : ℝ) + 1 - s by ring]
    dsimp [c, b']
    simp only [div_eq_mul_inv, mul_inv]
    ring

end Langlands.Analysis
