import Langlands.HarmonicAnalysis.UnitConjugation.CartanLogWeight
import Langlands.HarmonicAnalysis.UnitConjugation.CartanWeylMajorant

/-! # Integrability of the logarithmic majorant after Weyl integration -/

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory Set
open scoped ENNReal

/-- On a Cartan saturation, the discriminant in Weyl integration cancels
the two inverse square roots from the logarithmic weight and the orbital
integral of the cutoff. A small negative power controls the remaining
logarithmic factor on the contributing Cartan parameters. -/
theorem integrableOn_logPower_div_sqrt_of_cartanWeyl
    {Q C A : Type*} [MeasurableSpace Q] [MeasurableSpace C] [MeasurableSpace A]
    (ν : Measure Q) [SFinite ν] (μC : Measure C) [SFinite μC] (μA : Measure A)
    {p : Q × C → A} (hp : Measurable p)
    {Δ : A → ℝ} (hΔ : Measurable Δ) {δ : C → ℝ} (hδ : Measurable δ)
    (hδ0 : ∀ y, 0 ≤ δ y) (hinv : ∀ q y, Δ (p (q, y)) = δ y)
    {S U : Set A} (hS : MeasurableSet S) {K : Set C} (hK : MeasurableSet K)
    (hKfin : μC K ≠ ∞) {B ε : ℝ} (hB : ∀ y ∈ K, δ y ∈ Icc 0 B)
    (hε : 0 < ε) (hneg : IntegrableOn (fun y => δ y ^ (-ε)) K μC)
    {c : ℝ≥0∞} (hc : c ≠ 0)
    (hWeyl : ∀ f : A → ℝ≥0∞, Measurable f →
      (∫⁻ z, ENNReal.ofReal (δ z.2) * f (p z) ∂(ν.prod μC)) = c * ∫⁻ x in U, f x ∂μA)
    (hparams : ∀ q y, δ y ≠ 0 → p (q, y) ∈ S → y ∈ K)
    {b : ℝ≥0∞} (hb : b ≠ ∞)
    (hbound : ∀ y, ENNReal.ofReal (Real.sqrt (δ y)) *
      (∫⁻ q, S.indicator 1 (p (q, y)) ∂ν) ≤ b)
    (m : ℕ) :
    IntegrableOn (fun x => (1 + |Real.log (Δ x)|) ^ m / Real.sqrt (Δ x)) (S ∩ U) μA := by
  let weight (x : ℝ) := (1 + |Real.log x|) ^ m
  have hweight0 (x : ℝ) : 0 ≤ weight x := by dsimp [weight]; positivity
  have hlog : Measurable (fun x => |Real.log x|) := by
    simpa only [Real.norm_eq_abs] using Real.measurable_log.norm
  have hweight : Measurable weight := (measurable_const.add hlog).pow_const m
  let normWeight (x : ℝ) := ENNReal.ofReal (weight x / Real.sqrt x)
  have hnW : Measurable normWeight := (hweight.div measurable_id.sqrt).ennreal_ofReal
  let d (y : C) := ENNReal.ofReal (Real.sqrt (δ y))
  have hd : Measurable d := hδ.sqrt.ennreal_ofReal
  have hd_sq (y : C) : d y ^ 2 = ENNReal.ofReal (δ y) := by
    change ENNReal.ofReal (Real.sqrt (δ y)) ^ 2 = _
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hδ0 y)]
  have hcancel (y : C) : d y * normWeight (δ y) ≤ ENNReal.ofReal (weight (δ y)) := by
    change ENNReal.ofReal (Real.sqrt (δ y)) * ENNReal.ofReal (weight (δ y) / Real.sqrt (δ y)) ≤ _
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    by_cases hy : Real.sqrt (δ y) = 0
    · simpa only [hy, zero_mul] using hweight0 (δ y)
    · rw [mul_comm, div_mul_cancel₀ _ hy]
  have hi := integrableOn_logPower_of_negativePower μC hK hKfin hδ hB hε hneg m
  have hlogBound : (∫⁻ y in K, ENNReal.ofReal (weight (δ y)) ∂μC) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => hweight0 (δ y))).mp hi.hasFiniteIntegral
  have hNormalized : (∫⁻ y in K, d y * normWeight (δ y) ∂μC) ≠ ∞ :=
    ne_of_lt ((lintegral_mono hcancel).trans_lt hlogBound)
  have hI := integrableOn_of_cartanWeyl ν μC μA hp hd (hnW.comp hδ) (hnW.comp hΔ)
    (fun q y => congrArg normWeight (hinv q y)) hS hK hc
    (fun f hf => by simpa only [hd_sq] using hWeyl f hf)
    (fun q y hy hmem => hparams q y (fun hz => hy (by simp [d, hz])) hmem)
    hb hbound hNormalized
  have hreal (x : A) : (normWeight (Δ x)).toReal = weight (Δ x) / Real.sqrt (Δ x) :=
    ENNReal.toReal_ofReal (div_nonneg (hweight0 _) (Real.sqrt_nonneg _))
  simpa only [hreal, weight, Function.comp_apply] using hI

/-- Integrability on a compact cutoff follows from integrability on its
intersections with a finite family covering almost every point of the cutoff. -/
theorem integrableOn_of_ae_finite_saturations
    {ι A : Type*} [MeasurableSpace A] (μ : Measure A)
    {S : Set A} (hS : MeasurableSet S) (I : Finset ι) (U : ι → Set A) {f : A → ℝ}
    (hcover : ∀ᵐ x ∂μ.restrict S, ∃ i ∈ I, x ∈ U i)
    (hint : ∀ i ∈ I, IntegrableOn f (S ∩ U i) μ) :
    IntegrableOn f S μ := by
  refine (integrableOn_finset_iUnion.mpr hint).mono_set_ae ((ae_restrict_iff' hS).mp ?_)
  filter_upwards [ae_restrict_mem hS, hcover] with x hx ⟨i, hi, hxi⟩
  exact mem_iUnion₂.mpr ⟨i, hi, hx, hxi⟩

end Langlands.HarmonicAnalysis.UnitConjugation
