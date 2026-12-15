import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.NormNum

noncomputable section
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace Langlands.KazhdanPatterson.RankTwoMoments
variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}

/-- The extended L² norm of a nonnegative function on the spectral space. -/
def squareMass (m : Measure Ω) (f : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, f x ^ 2 ∂m) ^ ((2 : ℝ)⁻¹)

theorem squareMass_sq (m : Measure Ω) (f : Ω → ℝ≥0∞) :
    squareMass m f ^ 2 = ∫⁻ x, f x ^ 2 ∂m := by
  simpa only [squareMass, Nat.cast_ofNat] using
    ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) (∫⁻ x, f x ^ 2 ∂m)

theorem lintegral_density_le_squareMass {f w : Ω → ℝ≥0∞} (hf : Measurable f) (hw : Measurable w) :
    (∫⁻ x, f x ∂m.withDensity w) ≤ squareMass m w * squareMass m f := by
  rw [lintegral_withDensity_eq_lintegral_mul m hw hf]
  have ht : Real.HolderConjugate 2 2 := by constructor <;> norm_num
  simpa only [squareMass, one_div, ENNReal.rpow_two] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq m ht hw.aemeasurable hf.aemeasurable

/-- Test a nonnegative spectral function against all finite square-mass densities.
The function itself need not be known to have finite square mass beforehand. -/
theorem squareMass_le_of_density [SigmaFinite m] {f : Ω → ℝ≥0∞}
    (hf : Measurable f) (hft : ∀ x, f x ≠ ∞) {C : ℝ≥0∞}
    (h : ∀ w : Ω → ℝ≥0∞, Measurable w → squareMass m w ≠ ∞ →
      (∫⁻ x, f x ∂m.withDensity w) ≤ squareMass m w * C) : squareMass m f ≤ C := by
  let n := m.withDensity (fun x => f x ^ 2)
  have : SigmaFinite n := SigmaFinite.withDensity_of_ne_top' fun x => ENNReal.pow_ne_top (hft x)
  suffices hn : n univ ≤ C ^ 2 by
    rw [show n univ = ∫⁻ x, f x ^ 2 ∂m by simp [n, withDensity_apply]] at hn
    refine le_trans (ENNReal.rpow_le_rpow hn (by positivity : 0 ≤ (2 : ℝ)⁻¹)) ?_
    exact le_of_eq (by simpa only [Nat.cast_ofNat] using ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) C)
  rw [← iUnion_spanningSets n, (monotone_spanningSets n).measure_iUnion]
  refine iSup_le fun i => ?_
  let s := spanningSets n i
  have hs : MeasurableSet s := measurableSet_spanningSets n i
  let w := s.indicator f
  have hw : Measurable w := hf.indicator hs
  have hsq : squareMass m w ^ 2 = n s := by
    rw [squareMass_sq, show n s = _ from withDensity_apply _ hs, ← lintegral_indicator hs]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ s <;> simp [w, hx]
  have hfin : squareMass m w ≠ ∞ := by
    intro htop
    have hlt : squareMass m w ^ 2 < ∞ := hsq.trans_lt (measure_spanningSets_lt_top n i)
    simp [htop] at hlt
  have he : (∫⁻ x, f x ∂m.withDensity w) = squareMass m w ^ 2 := by
    rw [lintegral_withDensity_eq_lintegral_mul m hw hf, squareMass_sq]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ s <;> simp [w, hx, pow_two]
  rw [← hsq]
  apply pow_le_pow_left'
  by_cases hz : squareMass m w = 0
  · exact hz.le.trans zero_le
  apply (ENNReal.mul_le_mul_iff_right hz hfin).mp
  rw [← pow_two, ← he]
  exact h w hw hfin

/-- Transfer a family estimate valid for every measure on the parameter space to an
estimate of spectral square mass. The supremum is over group points and the finite
sum is over the differential operators occurring in the family estimate. -/
theorem squareMass_family [SigmaFinite m] {ι Y : Type*} (s : Finset ι)
    (a : Y → ℝ≥0∞) (g : ι → Y → Ω → ℝ≥0∞) (hg : ∀ i ∈ s, ∀ y, Measurable (g i y))
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (hft : ∀ x, f x ≠ ∞)
    {b B C : ℝ≥0∞} (hb : b ≠ 0) (hbt : b ≠ ∞)
    (h : ∀ ν : Measure Ω, b * (∫⁻ x, f x ∂ν) ≤ B * ⨆ y, a y * ∑ i ∈ s, ∫⁻ x, g i y x ∂ν)
    (hC : ∀ y, a y * ∑ i ∈ s, squareMass m (g i y) ≤ C) :
    squareMass m f ≤ B * C / b := by
  apply squareMass_le_of_density hf hft
  intro w hw _
  apply (ENNReal.mul_le_mul_iff_right hb hbt).mp
  refine (h (m.withDensity w)).trans ?_
  calc
    _ ≤ B * (squareMass m w * C) := by
      apply mul_le_mul' le_rfl
      refine iSup_le fun y => ?_
      calc
        _ ≤ a y * ∑ i ∈ s, squareMass m w * squareMass m (g i y) := by
          exact mul_le_mul' le_rfl (Finset.sum_le_sum fun i hi =>
            lintegral_density_le_squareMass (hg i hi y) hw)
        _ = squareMass m w * (a y * ∑ i ∈ s, squareMass m (g i y)) := by
          rw [← Finset.mul_sum, mul_left_comm]
        _ ≤ _ := mul_le_mul' le_rfl (hC y)
    _ = b * (squareMass m w * (B * C / b)) := by
      rw [mul_left_comm b, ENNReal.mul_div_cancel hb hbt, mul_left_comm]

end Langlands.KazhdanPatterson.RankTwoMoments
