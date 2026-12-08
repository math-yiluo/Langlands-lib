import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Power weights with quadratic horizontal growth -/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

set_option autoImplicit false

namespace Langlands

variable {ι : Type*} [Fintype ι]

local notation "V" => (ι → ℂ) × ℝ
local notation "ρ" => ((Fintype.card ι : ℝ) + 1)

/-- The horizontal coordinates have quadratic growth and the central
coordinate has linear growth. -/
def wittRadicalGauge (z : V) : ℝ :=
  1 + ‖z.1‖ ^ 2 + ‖z.2‖

theorem one_le_wittRadicalGauge (z : V) : 1 ≤ wittRadicalGauge z := by
  unfold wittRadicalGauge
  linarith [sq_nonneg ‖z.1‖, norm_nonneg z.2]

theorem continuous_wittRadicalGauge : Continuous (wittRadicalGauge : V → ℝ) :=
  (continuous_const.add (continuous_fst.norm.pow 2)).add continuous_snd.norm

private theorem finrank_horizontal : Module.finrank ℝ (ι → ℂ) = 2 * Fintype.card ι := by
  rw [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.mul_comm]

private theorem integrable_wittRadicalGauge_prod {p : ℝ} (hp : ρ < p) :
    Integrable (fun z : V => wittRadicalGauge z ^ (-p))
      ((volume : Measure (ι → ℂ)).prod (volume : Measure ℝ)) := by
  let e := p - ρ
  let q := 2 * (Fintype.card ι : ℝ) + e
  let s := 1 + e / 2
  have hq : (Module.finrank ℝ (ι → ℂ) : ℝ) < q := by
    rw [finrank_horizontal, Nat.cast_mul, Nat.cast_ofNat]
    dsimp [q, e]
    linarith
  have hs : (Module.finrank ℝ ℝ : ℝ) < s := by
    simp only [Module.finrank_self, Nat.cast_one, s, e]
    linarith
  have hq₀ : 0 ≤ q := (Nat.cast_nonneg _).trans hq.le
  have hs₀ : 0 ≤ s := (Nat.cast_nonneg _).trans hs.le
  have hsum : q / 2 + s = p := by dsimp [q, s, e]; ring
  have hw : Integrable (fun w : ι → ℂ => (1 + ‖w‖) ^ (-q)) :=
    integrable_one_add_norm hq
  have hu : Integrable (fun u : ℝ => (1 + ‖u‖) ^ (-s)) :=
    integrable_one_add_norm hs
  refine ((hw.mul_prod hu).const_mul ((2 : ℝ) ^ (q / 2))).mono'
    (continuous_wittRadicalGauge.rpow_const (fun z => Or.inl
      (zero_lt_one.trans_le (one_le_wittRadicalGauge z)).ne')).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
  let R := wittRadicalGauge z
  have hR : 0 < R := zero_lt_one.trans_le (one_le_wittRadicalGauge z)
  have h₁ : (1 + ‖z.1‖) ^ 2 ≤ 2 * R := by
    dsimp [R, wittRadicalGauge]
    nlinarith [sq_nonneg (‖z.1‖ - 1), abs_nonneg z.2]
  have h₂ : 1 + ‖z.2‖ ≤ R := by
    dsimp [R, wittRadicalGauge]
    linarith [sq_nonneg ‖z.1‖]
  have h₁' := Real.rpow_le_rpow (by positivity) h₁ (show 0 ≤ q / 2 by positivity)
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 1 + ‖z.1‖), Nat.cast_ofNat,
    show 2 * (q / 2) = q by ring, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le] at h₁'
  have h₂' := Real.rpow_le_rpow (by positivity) h₂ hs₀
  have hcross := mul_le_mul h₁' h₂' (by positivity) (by positivity)
  rw [mul_assoc, ← Real.rpow_add hR, hsum] at hcross
  have hpos₁ : 0 < 1 + ‖z.1‖ := by positivity
  have hpos₂ : 0 < 1 + ‖z.2‖ := by positivity
  change ‖R ^ (-p)‖ ≤ (2 : ℝ) ^ (q / 2) * ((1 + ‖z.1‖) ^ (-q) * (1 + ‖z.2‖) ^ (-s))
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hR.le _),
    Real.rpow_neg hR.le, Real.rpow_neg hpos₁.le, Real.rpow_neg hpos₂.le,
    ← mul_inv, ← div_eq_mul_inv, ← one_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hcross)

theorem integrable_wittRadicalGauge (ν : Measure V) [ν.IsAddHaarMeasure] {p : ℝ} (hp : ρ < p) :
    Integrable (fun z => wittRadicalGauge z ^ (-p)) ν := by
  rw [Measure.isAddLeftInvariant_eq_smul ν ((volume : Measure (ι → ℂ)).prod (volume : Measure ℝ))]
  exact (integrable_wittRadicalGauge_prod hp).smul_measure_nnreal

/-- Contraction by \(e^{-s}\) on the horizontal coordinates and \(e^{-2s}\)
on the central coordinate. -/
def wittRadicalDilation (s : ℝ) (z : V) : V :=
  (Real.exp (-s) • z.1, Real.exp (-(2 * s)) • z.2)

omit [Fintype ι] in
theorem continuous_wittRadicalDilation (s : ℝ) :
    Continuous (wittRadicalDilation (ι := ι) s) := by
  unfold wittRadicalDilation
  exact (continuous_fst.const_smul (Real.exp (-s))).prodMk
    (continuous_snd.const_smul (Real.exp (-(2 * s))))

private theorem map_exp_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (ν : Measure W) [ν.IsAddHaarMeasure] (s : ℝ) :
    ν.map (fun x : W => Real.exp (-s) • x) =
      ENNReal.ofReal (Real.exp ((Module.finrank ℝ W : ℝ) * s)) • ν := by
  let f : W →ₗ[ℝ] W := Real.exp (-s) • LinearMap.id
  have hf : ⇑f = fun x : W => Real.exp (-s) • x := rfl
  have hdet : LinearMap.det f = Real.exp (-s) ^ Module.finrank ℝ W := by
    simp [f, LinearMap.det_smul]
  rw [← hf, Measure.map_linearMap_addHaar_eq_smul_addHaar ν (by rw [hdet]; positivity),
    hdet, abs_of_pos (by positivity), ← Real.exp_nat_mul, ← Real.exp_neg, mul_neg, neg_neg]

theorem map_wittRadicalDilation (ν : Measure V) [ν.IsAddHaarMeasure] (s : ℝ) :
    ν.map (wittRadicalDilation s) = ENNReal.ofReal (Real.exp (2 * ρ * s)) • ν := by
  let μ := (volume : Measure (ι → ℂ)).prod (volume : Measure ℝ)
  let c := Measure.addHaarScalarFactor ν μ
  have hν : ν = c • μ := Measure.isAddLeftInvariant_eq_smul ν μ
  have hmap : μ.map (wittRadicalDilation s) = ENNReal.ofReal (Real.exp (2 * ρ * s)) • μ := by
    change μ.map (Prod.map (fun x : ι → ℂ => Real.exp (-s) • x)
      (fun x : ℝ => Real.exp (-(2 * s)) • x)) = _
    rw [← Measure.map_prod_map _ _ (continuous_const_smul _).measurable (continuous_const_smul _).measurable,
      map_exp_smul, map_exp_smul, Measure.prod_smul_left, Measure.prod_smul_right,
      smul_smul, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      finrank_horizontal, Module.finrank_self]
    congr 3
    push_cast
    ring
  rw [hν, Measure.map_smul _ (continuous_wittRadicalDilation s).measurable.aemeasurable, hmap,
    smul_comm]

end Langlands
