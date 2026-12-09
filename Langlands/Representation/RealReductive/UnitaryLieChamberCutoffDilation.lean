import Langlands.Analysis.SmoothIntervalParameterIntegral
import Langlands.Representation.RealReductive.UnitaryLieChamberCutoffTransform
import Langlands.Representation.RealReductive.UnitaryLieCollisionDilation

/-!
# Dilation and the scalar test in the cutoff transform

The chamber collision distribution's invariance under positive dilations
implies that the transform is homogeneous of degree zero in the covector.
For each fixed positive covector, the scalar-test pairing is a multiple of
evaluation at the origin.
-/

open Filter Function Langlands.Analysis MeasureTheory MeasureTheory.Measure Set
open scoped Classical ContDiff Distributions Matrix.Norms.Operator Topology

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Dual" => A →L[ℝ] ℝ
local notation "Tests" => TestFunction (E := A) ⊤ ℂ ⊤
local notation "ScalarTests" => TestFunction (E := ℝ) ⊤ ℂ ⊤

open private exists_cutoffTest from
  Langlands.Representation.RealReductive.UnitaryLieChamberCutoffTransform
open private smul_mem_unitaryLiePositiveCone from
  Langlands.Representation.RealReductive.UnitaryLiePositiveDualCone

theorem smul_mem_unitaryLiePositiveDualCone {ℓ : Dual}
    (hℓ : ℓ ∈ unitaryLiePositiveDualCone p) {s : ℝ} (hs : 0 < s) :
    s • ℓ ∈ unitaryLiePositiveDualCone p := by
  obtain ⟨ε, hε, h⟩ := hℓ
  exact ⟨s * ε, mul_pos hs hε, fun X hX => by
    change (s * ε) * ‖X‖ ≤ s * ℓ X
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h X hX) hs.le⟩

theorem unitaryLieChamberCutoffTransform_smul
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : TorusAngles ι n} (hw : θ ∈ unitaryLieAngleChamber w)
    (hθ : θ ∈ unitaryLiePositiveAngles p) (φ : ScalarTests) (ℓ : Dual)
    (hℓ : ℓ ∈ unitaryLiePositiveDualCone p) {s : ℝ} (hs : 0 < s) :
    unitaryLieChamberCutoffTransform μ w φ (s • ℓ) =
      unitaryLieChamberCutoffTransform μ w φ ℓ := by
  obtain ⟨F, hF⟩ := exists_cutoffTest φ ℓ hℓ
  let e : A ≃L[ℝ] A := (LinearEquiv.smulOfNeZero ℝ A s hs.ne').toContinuousLinearEquiv
  let H : Tests := ⟨fun X => F (s • X), F.contDiff.comp e.toContinuousLinearMap.contDiff,
    F.hasCompactSupport.comp_homeomorph e.toHomeomorph, subset_univ _⟩
  have hH : EqOn H (fun X => φ ((s • ℓ) X)) (unitaryLiePositiveCone p) := by
    intro X hX
    change F (s • X) = φ (s • ℓ X)
    rw [← map_smul]
    exact hF (smul_mem_unitaryLiePositiveCone hX hs.le)
  rw [unitaryLieChamberCutoffTransform_eq μ w hw hθ φ (s • ℓ)
      (smul_mem_unitaryLiePositiveDualCone hℓ hs) H hH,
    unitaryLieChamberCutoffTransform_eq μ w hw hθ φ ℓ hℓ F hF]
  exact unitaryLieChamberCollisionValue_smul μ F.contDiff F.hasCompactSupport hs w

private theorem exists_euler_primitive (φ : ScalarTests) (hφ0 : φ 0 = 0) :
    ∃ ψ : ScalarTests, ∀ t : ℝ, 0 ≤ t → t • deriv ψ t = φ t := by
  let h (t : ℝ) := ∫ u in (0 : ℝ)..1, deriv φ (u * t)
  have hφ := contDiff_infty_iff_deriv.mp φ.contDiff
  have hh : ContDiff ℝ ∞ h :=
    contDiff_intervalIntegral_of_joint (hφ.2.comp (contDiff_snd.mul contDiff_fst)) zero_le_one
  have hEuler (t : ℝ) : t • h t = φ t := by
    have hd (u : ℝ) : HasDerivAt (fun v => φ (v * t)) (t • deriv φ (u * t)) u := by
      have hcomp := (hφ.1 (u * t)).hasDerivAt.scomp u (hasDerivAt_mul_const t)
      exact hcomp
    have hmul : Continuous (fun u : ℝ => u * t) := continuous_id.mul continuous_const
    have hc : Continuous (fun u : ℝ => t • deriv φ (u * t)) :=
      (hφ.2.continuous.comp hmul).const_smul t
    change t • (∫ u in (0 : ℝ)..1, deriv φ (u * t)) = φ t
    rw [← intervalIntegral.integral_smul]
    simpa [hφ0] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun u _ => hd u)
        (hc.intervalIntegrable 0 1))
  obtain ⟨R, hR, hsupport⟩ := φ.hasCompactSupport.isBounded.subset_ball_lt 0 (0 : ℝ)
  have hzero (t : ℝ) (ht : R ≤ t) : h t = 0 := by
    have hpos := hR.trans_le ht
    have hφt : φ t = 0 := image_eq_zero_of_notMem_tsupport fun hmem => by
      have hball : ‖t‖ < R := by
        simpa only [Metric.mem_ball, dist_zero_right] using hsupport hmem
      exact (not_lt_of_ge ht) ((le_abs_self t).trans_lt hball)
    exact (smul_eq_zero.mp ((hEuler t).trans hφt)).resolve_left hpos.ne'
  let B (t : ℝ) := ∫ u in R..t, h u
  have hB (t : ℝ) : HasDerivAt B (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hh.continuous.intervalIntegrable R t)
      hh.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuous.continuousAt
  have hBdiff : ContDiff ℝ ∞ B := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun t => (hB t).differentiableAt, ?_⟩
    rw [show deriv B = h from funext fun t => (hB t).deriv]
    exact hh
  have hBzero (t : ℝ) (ht : R ≤ t) : B t = 0 := by
    change (∫ u in R..t, h u) = _
    rw [← intervalIntegral.integral_zero (a := R) (b := t)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact fun u hu => hzero u hu.1
  let χ : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 1 + 1, by positivity, lt_add_one _⟩
  let ψ : ScalarTests := ⟨fun t => χ.toFun t • B t, χ.contDiff.smul hBdiff,
    χ.hasCompactSupport.smul_right, subset_univ _⟩
  have hψ (t : ℝ) (ht : -1 < t) : ψ t = B t := by
    change χ.toFun t • B t = B t
    by_cases h : t ≤ R
    · have hball : t ∈ Metric.closedBall (0 : ℝ) χ.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        change |t| ≤ R + 1
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [χ.one_of_mem_closedBall hball, one_smul]
    · rw [hBzero _ (le_of_not_ge h), smul_zero]
  refine ⟨ψ, fun t ht => ?_⟩
  have hd : HasDerivAt ψ (h t) t := (hB t).congr_of_eventuallyEq <| by
    have hmem : t ∈ Ioi (-1) := show -1 < t by linarith
    filter_upwards [isOpen_Ioi.mem_nhds hmem] with u hu
    exact hψ u hu
  rw [hd.deriv, hEuler]

/-- In a chamber meeting the positive angle cone, the cutoff pairing at a
positive covector kills every scalar test vanishing at zero. -/
theorem unitaryLieChamberCutoffTransform_eq_zero_of_apply_zero
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : TorusAngles ι n} (hw : θ ∈ unitaryLieAngleChamber w)
    (hθ : θ ∈ unitaryLiePositiveAngles p) (φ : ScalarTests) (hφ : φ 0 = 0)
    (ℓ : Dual) (hℓ : ℓ ∈ unitaryLiePositiveDualCone p) :
    unitaryLieChamberCutoffTransform μ w φ ℓ = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_euler_primitive φ hφ
  obtain ⟨g, hg, hd⟩ := hasDerivAt_unitaryLieChamberCutoffTransform μ w hw hθ ψ ℓ ℓ hℓ
  have hd₀ : HasDerivAt (fun t : ℝ => unitaryLieChamberCutoffTransform μ w ψ (ℓ + t • ℓ))
      0 0 := by
    have hc := hasDerivAt_const (0 : ℝ) (unitaryLieChamberCutoffTransform μ w ψ ℓ)
    apply hc.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds (show (0 : ℝ) ∈ Ioi (-1) from by norm_num)] with t ht
    change -1 < t at ht
    rw [show ℓ + t • ℓ = (1 + t) • ℓ by rw [add_smul, one_smul]]
    exact unitaryLieChamberCutoffTransform_smul μ w hw hθ ψ ℓ hℓ (by linarith)
  have hgφ : EqOn g (fun X => φ (ℓ X)) (unitaryLiePositiveCone p) := by
    obtain ⟨ε, hε, h⟩ := hℓ
    exact fun X hX => (hg hX).trans (hψ (ℓ X) ((by positivity : 0 ≤ ε * ‖X‖).trans (h X hX)))
  exact (unitaryLieChamberCutoffTransform_eq μ w hw hθ φ ℓ hℓ g hgφ).trans (hd.unique hd₀)

theorem unitaryLieChamberCutoffTransform_eq_mul_apply_zero
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : TorusAngles ι n} (hw : θ ∈ unitaryLieAngleChamber w)
    (hθ : θ ∈ unitaryLiePositiveAngles p) (φ ψ : ScalarTests) (hψ : ψ 0 = 1)
    (ℓ : Dual) (hℓ : ℓ ∈ unitaryLiePositiveDualCone p) :
    unitaryLieChamberCutoffTransform μ w φ ℓ =
      φ 0 * unitaryLieChamberCutoffTransform μ w ψ ℓ := by
  obtain ⟨F, hF⟩ := exists_cutoffTest φ ℓ hℓ
  obtain ⟨H, hH⟩ := exists_cutoffTest ψ ℓ hℓ
  have hsub : EqOn (F - φ 0 • H) (fun X => (φ - φ 0 • ψ) (ℓ X))
      (unitaryLiePositiveCone p) := by
    intro X hX
    change F X - φ 0 * H X = φ (ℓ X) - φ 0 * ψ (ℓ X)
    rw [hF hX, hH hX]
  have hz : (φ - φ 0 • ψ) 0 = 0 := by
    change φ 0 - φ 0 * ψ 0 = 0
    simp [hψ]
  have h := unitaryLieChamberCutoffTransform_eq_zero_of_apply_zero μ w hw hθ _ hz ℓ hℓ
  rw [unitaryLieChamberCutoffTransform_eq μ w hw hθ _ ℓ hℓ _ hsub, map_sub, map_smul] at h
  rw [unitaryLieChamberCutoffTransform_eq μ w hw hθ φ ℓ hℓ F hF,
    unitaryLieChamberCutoffTransform_eq μ w hw hθ ψ ℓ hℓ H hH]
  exact sub_eq_zero.mp h

private def scalarCutoffBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private def scalarCutoffAtZero : ScalarTests :=
  ⟨fun t => scalarCutoffBump.toFun t • (1 : ℂ), scalarCutoffBump.contDiff.smul contDiff_const,
    scalarCutoffBump.hasCompactSupport.smul_right, subset_univ _⟩

/-- The coefficient of evaluation at zero in the scalar-test pairing. -/
def unitaryLieChamberCutoffCoefficient (μ : Measure G) [IsHaarMeasure μ]
    (w : UnitaryWeylGroup ι n) (ℓ : Dual) : ℂ :=
  unitaryLieChamberCutoffTransform μ w scalarCutoffAtZero ℓ

theorem unitaryLieChamberCutoffTransform_eq_apply_zero_mul_coefficient
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : TorusAngles ι n} (hw : θ ∈ unitaryLieAngleChamber w)
    (hθ : θ ∈ unitaryLiePositiveAngles p) (φ : ScalarTests)
    (ℓ : Dual) (hℓ : ℓ ∈ unitaryLiePositiveDualCone p) :
    unitaryLieChamberCutoffTransform μ w φ ℓ = φ 0 * unitaryLieChamberCutoffCoefficient μ w ℓ := by
  have hψ : scalarCutoffAtZero 0 = 1 := by
    change scalarCutoffBump.toFun 0 • (1 : ℂ) = 1
    rw [scalarCutoffBump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), one_smul]
  exact unitaryLieChamberCutoffTransform_eq_mul_apply_zero μ w hw hθ φ scalarCutoffAtZero hψ ℓ hℓ

end

end Langlands.RealReductive
