import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Prod

/-! # Integrating a majorant on one Cartan saturation -/

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory Set
open scoped ENNReal

/-- The Weyl integral of a conjugacy-invariant weight on a cut-off saturation is
finite if the normalized orbital integral of the cutoff is bounded and the
normalized weight has finite integral over its contributing Cartan parameters. -/
theorem integrableOn_of_cartanWeyl
    {Q C A : Type*} [MeasurableSpace Q] [MeasurableSpace C] [MeasurableSpace A]
    (ν : Measure Q) [SFinite ν] (μC : Measure C) [SFinite μC] (μA : Measure A)
    {p : Q × C → A} (hp : Measurable p)
    {d wC : C → ℝ≥0∞} (hd : Measurable d) (hwC : Measurable wC)
    {w : A → ℝ≥0∞} (hw : Measurable w) (hinv : ∀ q y, w (p (q, y)) = wC y)
    {S U : Set A} (hS : MeasurableSet S) {K : Set C} (hK : MeasurableSet K)
    {c : ℝ≥0∞} (hc : c ≠ 0)
    (hWeyl : ∀ f : A → ℝ≥0∞, Measurable f →
      (∫⁻ z, (d z.2) ^ 2 * f (p z) ∂(ν.prod μC)) = c * ∫⁻ x in U, f x ∂μA)
    (hparams : ∀ q y, d y ≠ 0 → p (q, y) ∈ S → y ∈ K)
    {b : ℝ≥0∞} (hb : b ≠ ∞)
    (hbound : ∀ y, d y * (∫⁻ q, S.indicator 1 (p (q, y)) ∂ν) ≤ b)
    (hweight : (∫⁻ y in K, d y * wC y ∂μC) ≠ ∞) :
    IntegrableOn (fun x => (w x).toReal) (S ∩ U) μA := by
  let cutoff (q : Q) (y : C) := S.indicator (1 : A → ℝ≥0∞) (p (q, y))
  have hcutoff (y : C) : Measurable (fun q => cutoff q y) :=
    (measurable_const.indicator hS).comp (hp.comp (measurable_id.prodMk measurable_const))
  have hsplit (q : Q) (y : C) :
      (d y) ^ 2 * S.indicator w (p (q, y)) =
        ((d y * wC y) * d y) * cutoff q y := by
    by_cases hmem : p (q, y) ∈ S
    · simp only [cutoff, indicator_of_mem hmem, Pi.one_apply, mul_one, hinv, pow_two]
      ac_rfl
    · simp [cutoff, indicator_of_notMem hmem]
  have hf : Measurable (S.indicator w) := hw.indicator hS
  have hproduct : Measurable (fun z : Q × C => (d z.2) ^ 2 * S.indicator w (p z)) :=
    ((hd.comp measurable_snd).pow_const 2).mul (hf.comp hp)
  have hfubini :
      (∫⁻ z, (d z.2) ^ 2 * S.indicator w (p z) ∂(ν.prod μC)) =
        ∫⁻ y, (d y * wC y) * (d y * ∫⁻ q, cutoff q y ∂ν) ∂μC := by
    rw [lintegral_prod_symm' _ hproduct]
    apply lintegral_congr
    intro y
    simp_rw [hsplit]
    rw [lintegral_const_mul _ (hcutoff y), mul_assoc]
  have hfinite :
      (∫⁻ y, (d y * wC y) * (d y * ∫⁻ q, cutoff q y ∂ν) ∂μC) ≤
        b * ∫⁻ y in K, d y * wC y ∂μC := by
    have hnormalized : Measurable (fun y => d y * wC y) := hd.mul hwC
    rw [← lintegral_indicator hK, ← lintegral_const_mul b (hnormalized.indicator hK)]
    apply lintegral_mono
    intro y
    dsimp only
    by_cases hmem : y ∈ K
    · rw [indicator_of_mem hmem, mul_comm b]
      gcongr
      exact hbound y
    · rw [indicator_of_notMem hmem]
      by_cases hz : d y = 0
      · simp [hz]
      · have hzero (q : Q) : cutoff q y = 0 :=
          indicator_of_notMem (fun hs => hmem (hparams q y hz hs)) _
        simp [hzero]
  have hscaled : c * (∫⁻ x in U, S.indicator w x ∂μA) ≠ ∞ := by
    rw [← hWeyl _ hf, hfubini]
    exact ne_of_lt (hfinite.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hb hweight)))
  refine integrable_toReal_of_lintegral_ne_top hw.aemeasurable ?_
  rw [← Measure.restrict_restrict hS, ← lintegral_indicator hS]
  intro htop
  exact hscaled (by rw [htop, ENNReal.mul_top hc])

end Langlands.HarmonicAnalysis.UnitConjugation
