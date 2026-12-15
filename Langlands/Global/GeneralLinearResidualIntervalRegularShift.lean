import Langlands.Global.GeneralLinearResidualIntervalGramPlane

/-! # Shifting an interval plane without poles -/
noncomputable section
open Complex Filter Langlands.Analysis MeasureTheory Set Submodule
open scoped RealInnerProductSpace Topology ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.Global.GeneralLinearResidual

variable {k : ℕ} {m d : Fin k → ℕ} {u : IntervalCentreEuclideanSpace m d}

/-- Analytic and decay assumptions on a pole-free strip of interval centres. -/
def IsRegularIntervalStrip (hu : ‖u‖ = 1) (b a : ℝ) (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) : Prop :=
  (∀ᵐ w, DifferentiableOn ℂ (g w) (Icc b a ×ℂ univ)) ∧ Measurable (Function.uncurry g) ∧
    HasIntervalCentreStripDecay hu b a g

namespace IsRegularIntervalStrip
variable {hu : ‖u‖ = 1} {b a : ℝ} {g : (ℝ ∙ u)ᗮ → ℂ → ℂ}

theorem integrable (hg : IsRegularIntervalStrip hu b a g) {r : ℝ} (hr : r ∈ Icc b a) :
    Integrable (intervalCentreWallIntegrand hu g r) := by
  obtain ⟨_, hgm, M, p, _, hp, hdecay⟩ := hg
  let E := IntervalCentreEuclideanSpace m d
  let e := unitLineCoordinates u hu
  have he : Measurable e.symm := e.symm.toContinuousLinearEquiv.continuous.measurable
  have hmap : Measurable (fun y : E => ((e.symm y).1, (r : ℂ) + (e.symm y).2 * I)) :=
    (measurable_fst.comp he).prodMk (by fun_prop)
  refine ((integrable_one_add_norm (μ := volume (α := E)) hp).const_mul M).mono'
    ((hgm.comp hmap).aestronglyMeasurable) ?_
  filter_upwards with y
  let v := e.symm y
  let ζ : ℂ := r + v.2 * I
  have hζre : ζ.re = r := by simp [ζ]
  have hζim : ζ.im = v.2 := by simp [ζ]
  have hb := hdecay v.1 ζ (hζre.symm ▸ hr)
  rw [hζim, show unitLineCoordinates u hu (v.1, v.2) = y from e.apply_symm_apply y] at hb
  exact hb

theorem horizontal (hg : IsRegularIntervalStrip hu b a g) (hba : b ≤ a)
    (w : (ℝ ∙ u)ᗮ) (hgt : ℝ → ℝ) (hhgt : ∀ T, 0 ≤ T → |hgt T| = T) :
    Tendsto (fun T => horizontalSegmentIntegral (g w) b a (hgt T)) atTop (𝓝 0) := by
  obtain ⟨_, _, M, p, hM, hp, hdecay⟩ := hg
  have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hp
  let e := unitLineCoordinates u hu
  have htail : Tendsto (fun T : ℝ => (1 + T) ^ (-p)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp0).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  refine tendsto_horizontalIntegral_zero hgt (ε := fun T => M * (1 + T) ^ (-p))
    (by simpa using htail.const_mul M) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT r hr
  let ζ : ℂ := r + hgt T * I
  have hζre : ζ.re = r := by simp [ζ]
  have hζim : ζ.im = hgt T := by simp [ζ]
  have hz : ζ.re ∈ Icc b a := by simpa only [hζre, min_eq_left hba, max_eq_right hba] using hr
  have hheight : T ≤ ‖e (w, ζ.im)‖ := by
    have hinner : ⟪u, e (w, ζ.im)⟫ = ζ.im := by
      change (e.symm (e (w, ζ.im))).2 = ζ.im
      rw [LinearEquiv.symm_apply_apply]
    have hnorm := abs_real_inner_le_norm u (e (w, ζ.im))
    rw [hinner, hζim, hhgt T hT, hu, one_mul] at hnorm
    simpa only [hζim] using hnorm
  exact (hdecay w ζ hz).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr hp0.le)) hM)

theorem integral_eq (hg : IsRegularIntervalStrip hu b a g) (hba : b ≤ a) :
    (∫ y, intervalCentreWallIntegrand hu g a y) = ∫ y, intervalCentreWallIntegrand hu g b y := by
  let e := unitLineCoordinates u hu
  have he := measurePreserving_unitLineCoordinates hu
  let wall (r : ℝ) (p : (ℝ ∙ u)ᗮ × ℝ) := g p.1 (r + p.2 * I)
  have hwall_eval (r : ℝ) (p : (ℝ ∙ u)ᗮ × ℝ) :
      intervalCentreWallIntegrand hu g r (e p) = wall r p := by
    simp only [e, intervalCentreWallIntegrand, LinearEquiv.symm_apply_apply, wall]
  have hwall (r : ℝ) (hr : r ∈ Icc b a) : Integrable (wall r) (volume.prod volume) := by
    have hcomp := he.integrable_comp_of_integrable (hg.integrable hr)
    change Integrable (fun p => intervalCentreWallIntegrand hu g r (e p)) (volume.prod volume) at hcomp
    simpa only [hwall_eval] using hcomp
  have ha := hwall a ⟨hba, le_rfl⟩
  have hb := hwall b ⟨le_rfl, hba⟩
  have hfubini (r : ℝ) (hr : Integrable (wall r) (volume.prod volume)) :
      (∫ y, intervalCentreWallIntegrand hu g r y) = ∫ w, verticalLineIntegral (g w) r := by
    have hchange := he.integral_comp (measurableEmbedding_unitLineCoordinates hu)
      (intervalCentreWallIntegrand hu g r)
    change (∫ p, intervalCentreWallIntegrand hu g r (e p) ∂(volume.prod volume)) = _ at hchange
    rw [← hchange]
    simp only [hwall_eval, integral_prod _ hr, verticalLineIntegral, wall]
  rw [hfubini a ha, hfubini b hb]
  apply integral_congr_ae
  filter_upwards [hg.1, ha.prod_right_ae, hb.prod_right_ae] with w hw hwa hwb
  have hbot := hg.horizontal hba w (fun T => -T) (fun T hT => by simp [abs_of_nonneg hT])
  have htop := hg.horizontal hba w id (fun T hT => abs_of_nonneg hT)
  have heq := verticalLineIntegral_sub_eq_residues ∅ (g w) hba (by simp) hw
    (by simpa using hwa) (by simpa using hwb)
    (by simpa [horizontalSegmentIntegral] using hbot)
    (by simpa [horizontalSegmentIntegral] using htop)
  simp only [Finset.prod_empty, div_one, Finset.sum_empty, mul_zero, sub_eq_zero] at heq
  exact mul_left_cancel₀ I_ne_zero heq

end IsRegularIntervalStrip

namespace HeightIntervalChart
variable {r : ℕ} (D : HeightIntervalChart r)

theorem wallEntry_eq_of_regular (x : D.Centre) {v : IntervalCentreEuclideanSpace D.m D.d}
    {hv : ‖v‖ = 1} (τ : Equiv.Perm (Fin r)) {b a : ℝ} {g : (ℝ ∙ v)ᗮ → ℂ → ℂ}
    (hg : IsRegularIntervalStrip hv b a g) (hba : b ≤ a) :
    D.wallEntry x hv τ g a = D.wallEntry x hv τ g b := by
  funext y z
  let G (w : (ℝ ∙ v)ᗮ) (ζ : ℂ) := g w ζ * weylHeightTest τ y z (D.lineParameter x v w ζ)
  have hG : IsRegularIntervalStrip hv b a G := by
    refine ⟨?_, hg.2.1.mul ((weylHeightTest_differentiable τ y z).continuous.comp
      (D.continuous_lineParameter x v)).measurable,
      D.stripDecay_mul_weylHeightTest x hv τ y z hg.2.2⟩
    filter_upwards [hg.1] with w hw
    exact hw.mul ((weylHeightTest_differentiable τ y z).comp
      (D.differentiable_lineParameter x v w)).differentiableOn
  exact congrArg (fun s : ℂ => conj s) (hG.integral_eq hba)

end HeightIntervalChart
end Langlands.Global.GeneralLinearResidual
