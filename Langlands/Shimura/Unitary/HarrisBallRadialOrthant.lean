import Langlands.Analysis.SimplexOrthantChangeOfVariables
import Langlands.Shimura.Unitary.HarrisBallMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Squared radial coordinates for the invariant ball measure -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Analysis

variable {r : ℕ}

private theorem map_normSq_volume :
    Measure.map Complex.normSq volume =
      ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Ioi 0) := by
  let μ := Measure.map Complex.normSq volume
  let ν := ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Ioi 0)
  have hν (a : ℝ) : ν (Iic a) = ENNReal.ofReal a * ENNReal.ofReal Real.pi := by
    rw [show ν = _ from rfl, Measure.smul_apply, Measure.restrict_apply measurableSet_Iic,
      show Iic a ∩ Ioi (0 : ℝ) = Ioc 0 a by ext y; simp [and_comm], Real.volume_Ioc]
    simp [mul_comm]
  have hμ (a : ℝ) : μ (Iic a) = ENNReal.ofReal a * ENNReal.ofReal Real.pi := by
    rw [show μ = Measure.map Complex.normSq volume from rfl,
      Measure.map_apply Complex.continuous_normSq.measurable measurableSet_Iic]
    by_cases ha : 0 ≤ a
    · have hpre : Complex.normSq ⁻¹' Iic a = Metric.closedBall 0 (Real.sqrt a) := by
        ext z
        rw [Metric.mem_closedBall, dist_zero_right]
        change Complex.normSq z ≤ a ↔ ‖z‖ ≤ Real.sqrt a
        rw [Complex.normSq_eq_norm_sq, ← sq_le_sq₀ (norm_nonneg z) (Real.sqrt_nonneg a),
          Real.sq_sqrt ha]
      rw [hpre, Complex.volume_closedBall, ← ENNReal.ofReal_pow (Real.sqrt_nonneg a),
        Real.sq_sqrt ha]
      simp [← NNReal.coe_real_pi]
    · have hpre : Complex.normSq ⁻¹' Iic a = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun z hz => ha ((Complex.normSq_nonneg z).trans hz)
      simp [hpre, ENNReal.ofReal_eq_zero.mpr (le_of_not_ge ha)]
  have hfin (a : ℝ) : μ (Iic a) ≠ ∞ := by
    rw [hμ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine Measure.ext_of_Ioc' μ ν (fun a b hab => ?_) (fun a b hab => ?_)
  · exact ne_top_of_le_ne_top (hfin b) (measure_mono Ioc_subset_Iic_self)
  · rw [← Iic_sdiff_Iic,
      measure_sdiff (μ := μ) (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (hfin a),
      measure_sdiff (μ := ν) (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (by
        rw [hν a, ← hμ a]
        exact hfin a), hμ, hμ, hν, hν]

private def squaredModuli (z : Fin r → ℂ) : Fin r → ℝ :=
  fun i => Complex.normSq (z i)

private theorem measurable_squaredModuli : Measurable (squaredModuli (r := r)) :=
  Measurable.of_eval fun i => Complex.continuous_normSq.measurable.comp (measurable_pi_apply i)

private theorem map_squaredModuli_volume :
    Measure.map (squaredModuli (r := r)) volume =
      ENNReal.ofReal Real.pi ^ r • positiveOrthantMeasure r := by
  have : SigmaFinite (Measure.map Complex.normSq volume) := by
    rw [map_normSq_volume, show ENNReal.ofReal Real.pi = (NNReal.pi : ℝ≥0∞) by
      simp [← NNReal.coe_real_pi], Measure.coe_nnreal_smul]
    infer_instance
  have : SigmaFinite (ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Ioi 0)) := by
    rw [show ENNReal.ofReal Real.pi = (NNReal.pi : ℝ≥0∞) by
      simp [← NNReal.coe_real_pi], Measure.coe_nnreal_smul]
    infer_instance
  rw [volume_pi]
  change Measure.map (fun (z : Fin r → ℂ) i => Complex.normSq (z i))
      (Measure.pi (fun _ => volume)) = _
  rw [Measure.pi_map_pi (fun i => Complex.continuous_normSq.measurable.aemeasurable)]
  simp only [map_normSq_volume]
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, positiveOrthantMeasure, Measure.pi_pi]
  simp [Finset.prod_mul_distrib]

private def belowOne (r : ℕ) : Set (Fin r → ℝ) := {y | ∑ i, y i < 1}

private theorem measurableSet_belowOne : MeasurableSet (belowOne r) :=
  measurableSet_lt ((continuous_finsetSum _ (fun i _ => continuous_apply i)).measurable)
    measurable_const

private theorem map_squaredModuli_ballRestricted :
    Measure.map (squaredModuli (r := r)) (volume.restrict (harrisNegativeBallSet r)) =
      ENNReal.ofReal Real.pi ^ r • (volume.restrict (openAffineSimplex r)) := by
  change Measure.map (squaredModuli (r := r))
    (volume.restrict (squaredModuli ⁻¹' belowOne r)) = _
  rw [← Measure.restrict_map measurable_squaredModuli measurableSet_belowOne,
    map_squaredModuli_volume, Measure.restrict_smul, positiveOrthantMeasure,
    ← Measure.restrict_pi_pi (fun _ : Fin r => volume), ← volume_pi,
    Measure.restrict_restrict measurableSet_belowOne]
  congr 2
  ext y
  simp [belowOne, openAffineSimplex, and_comm]

/-- In the coordinates `|zᵢ|² / (1 - ∑ |zⱼ|²)`, the invariant ball measure pushes
forward to `π ^ r` times Lebesgue measure on the positive orthant. -/
def HarrisBallRadialOrthantStatement : Prop :=
  ∀ (r : ℕ) (f : (Fin r → ℝ) → ℝ≥0∞), Measurable f →
    (∫⁻ z, f (affineSimplexToOrthant (fun i => Complex.normSq (z i))) ∂ballMeasure r) =
      ENNReal.ofReal Real.pi ^ r * ∫⁻ x, f x ∂positiveOrthantMeasure r

theorem harrisBallRadialOrthant : HarrisBallRadialOrthantStatement := by
  intro r f hf
  have hm : Measurable (affineSimplexToOrthant (n := r)) := by
    unfold affineSimplexToOrthant
    exact (measurable_const.sub (Finset.measurable_sum _ fun i _ =>
      measurable_pi_apply i)).inv.smul measurable_id
  change (∫⁻ z, (f ∘ affineSimplexToOrthant ∘ squaredModuli) z ∂ballMeasure r) = _
  rw [lintegral_ballMeasure (hf.comp (hm.comp measurable_squaredModuli))]
  have hd : Measurable (fun y : Fin r → ℝ =>
      ENNReal.ofReal ((1 - ∑ i, y i)⁻¹ ^ (r + 1))) :=
    ((measurable_const.sub (Finset.measurable_sum _ fun i _ =>
      measurable_pi_apply i)).inv.pow_const _).ennreal_ofReal
  let g (y : Fin r → ℝ) :=
    ENNReal.ofReal ((1 - ∑ i, y i)⁻¹ ^ (r + 1)) * f (affineSimplexToOrthant y)
  have hg : Measurable g := hd.mul (hf.comp hm)
  change (∫⁻ z in harrisNegativeBallSet r, g (squaredModuli z)) = _
  rw [← lintegral_map hg measurable_squaredModuli,
    map_squaredModuli_ballRestricted, lintegral_smul_measure]
  exact congrArg (ENNReal.ofReal Real.pi ^ r * ·) (simplexOrthantChangeOfVariables r f)

end Langlands.Shimura
