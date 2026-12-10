import Langlands.Representation.RealReductive.UnitaryLieCutoffDualConstancy

/-!
# Mixed moments of the chamber collision distribution
-/

open Filter Function Langlands.Shimura Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Classical ContDiff Distributions Matrix.Norms.Operator Topology

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "Angles" => TorusAngles ι n
local notation "Dual" => A →L[ℝ] ℝ
local notation "G" => productUnitaryGroup ι n p
local notation "Tests" => TestFunction (E := A) ⊤ ℂ ⊤
local notation "ScalarTests" => TestFunction (E := ℝ) ⊤ ℂ ⊤

/-- The angles of the imaginary signature diagonal representing the cone trace. -/
def unitaryLieConeTraceAngles (p : ι → ℕ) : Angles :=
  fun a => if a.2.val < p a.1 then 1 else -1

theorem unitaryLieConeTrace_eq_negativeTrace (p : ι → ℕ) :
    unitaryLieConeTrace (n := n) p =
      unitaryLieNegativeTraceCovector (torusAngleMap ι n (unitaryLieConeTraceAngles p)) := by
  have hdiag (i : ι) : torusAngleMap ι n (unitaryLieConeTraceAngles p) i =
      Complex.I • signatureMatrix n (p i) := by
    rw [torusAngleMap_apply, signatureMatrix, ← diagonal_smul]
    congr 1
    funext a
    by_cases ha : a.val < p i <;> simp [unitaryLieConeTraceAngles, ha]
  apply ContinuousLinearMap.ext
  intro X
  rw [unitaryLieConeTrace_apply, unitaryLieNegativeTraceCovector_apply, productTraceForm_apply,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hdiag, smul_mul_assoc, unitaryLieHermitianCoordinate, neg_smul, trace_neg, Complex.neg_re]

/-- Some regular imaginary diagonal has a covector uniformly positive on the cone. -/
theorem exists_unitaryLieRegularPositiveTraceAngles (p : ι → ℕ) :
    (unitaryLieRegularPositiveTraceAngles (n := n) p).Nonempty := by
  let U := torusAngleMap ι n ⁻¹' unitaryLiePositiveTraceParameters p
  have hU : IsOpen U := (isOpen_unitaryLiePositiveTraceParameters p).preimage
    (torusAngleMap ι n).toContinuousLinearMap.continuous
  have hθ₀ : unitaryLieConeTraceAngles p ∈ U := by
    change unitaryLieNegativeTraceCovector (torusAngleMap ι n (unitaryLieConeTraceAngles p)) ∈
      unitaryLiePositiveDualCone p
    rw [← unitaryLieConeTrace_eq_negativeTrace]
    exact unitaryLieConeTrace_mem_positiveDualCone p
  obtain ⟨η, hv, hη⟩ := (dense_unitaryRegularAngles (ι := ι) (n := n)).exists_mem_open hU ⟨_, hθ₀⟩
  refine ⟨η, ?_, hη⟩
  change vandermonde ι n η ≠ 0 at hv
  unfold vandermonde at hv
  intro i a b hab
  by_contra hne
  have hroot {k l : Fin n} (hlt : k < l) : η (i, k) ≠ η (i, l) := by
    intro he
    have hi := Finset.prod_ne_zero_iff.mp hv i (Finset.mem_univ _)
    have hk := Finset.prod_ne_zero_iff.mp hi k (Finset.mem_univ _)
    have hl := Finset.prod_ne_zero_iff.mp hk l (Finset.mem_univ _)
    simp [hlt, he] at hl
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hroot hlt hab
  · exact hroot hgt hab.symm

private theorem exists_scalarTest_primitive (ψ : ScalarTests) :
    ∃ φ : ScalarTests, EqOn (deriv φ) ψ (Ioi (-1)) := by
  obtain ⟨R, hR, hsupport⟩ := ψ.hasCompactSupport.isBounded.subset_ball_lt 0 (0 : ℝ)
  let B (t : ℝ) := ∫ u in R..t, ψ u
  have hB (t : ℝ) : HasDerivAt B (ψ t) t :=
    intervalIntegral.integral_hasDerivAt_right (ψ.continuous.intervalIntegrable R t)
      (ψ.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) ψ.continuous.continuousAt
  have hBdiff : ContDiff ℝ ∞ B := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun t => (hB t).differentiableAt, ?_⟩
    rw [show deriv B = ψ from funext fun t => (hB t).deriv]
    exact ψ.contDiff
  have hBzero (t : ℝ) (ht : R ≤ t) : B t = 0 := by
    change (∫ u in R..t, ψ u) = _
    rw [← intervalIntegral.integral_zero (a := R) (b := t)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro u hu
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have hball : ‖u‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hsupport hm
    exact (not_lt_of_ge hu.1) ((le_abs_self u).trans_lt hball)
  let χ : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 1 + 1, by positivity, lt_add_one _⟩
  let φ : ScalarTests := ⟨fun t => χ.toFun t • B t, χ.contDiff.smul hBdiff,
    χ.hasCompactSupport.smul_right, subset_univ _⟩
  have hφ (t : ℝ) (ht : -1 < t) : φ t = B t := by
    change χ.toFun t • B t = B t
    by_cases h : t ≤ R
    · have hball : t ∈ Metric.closedBall (0 : ℝ) χ.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        change |t| ≤ R + 1
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [χ.one_of_mem_closedBall hball, one_smul]
    · rw [hBzero _ (le_of_not_ge h), smul_zero]
  refine ⟨φ, fun t ht => ?_⟩
  have hd : HasDerivAt φ (ψ t) t := (hB t).congr_of_eventuallyEq <| by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    exact hφ u hu
  exact hd.deriv

private theorem exists_scalarTest_iteratedPrimitive (ψ : ScalarTests) (j : ℕ) :
    ∃ φ : ScalarTests, EqOn (iteratedDeriv j φ) ψ (Ioi (-1)) := by
  induction j with
  | zero => exact ⟨ψ, fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨φ, hφ⟩ := ih
    obtain ⟨χ, hχ⟩ := exists_scalarTest_primitive φ
    exact ⟨χ, by rw [iteratedDeriv_succ']; exact (hχ.iteratedDeriv_of_isOpen isOpen_Ioi j).trans hφ⟩

set_option backward.isDefEq.respectTransparency false in
/-- All positive-order mixed moments with a scalar cutoff vanish in a chamber
    meeting the positive angle cone, at every regular positive diagonal trace
    parameter. The ambient test may be any compact representative on the cone. -/
theorem unitaryLieChamberCollisionDistribution_eq_zero_of_cutoffMoment
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    {η : Angles} (hη : η ∈ unitaryLieRegularPositiveTraceAngles p)
    (ψ : ScalarTests) {j : ℕ} (hj : 0 < j) (v : Fin j → Dual) (F : Tests)
    (hF : EqOn F (fun X => (∏ i, (v i X : ℂ)) *
      ψ (unitaryLieNegativeTraceCovector (torusAngleMap ι n η) X)) (unitaryLiePositiveCone p)) :
    unitaryLieChamberCollisionDistribution μ w F = 0 := by
  let ℓ := unitaryLieNegativeTraceCovector (torusAngleMap ι n η)
  obtain ⟨φ, hφ⟩ := exists_scalarTest_iteratedPrimitive ψ j
  have hℓ : ℓ ∈ unitaryLiePositiveDualCone p := hη.2
  have hn (X : A) (hX : X ∈ unitaryLiePositiveCone p) : 0 ≤ ℓ X := by
    obtain ⟨ε, hε, hb⟩ := hℓ
    exact (mul_nonneg hε.le (norm_nonneg _)).trans (hb X hX)
  have hF' : EqOn F (fun X => (∏ i, (v i X : ℂ)) * iteratedDeriv j φ (ℓ X))
      (unitaryLiePositiveCone p) := by
    intro X hX
    change F X = (∏ i, (v i X : ℂ)) * iteratedDeriv j φ (ℓ X)
    rw [hφ (show ℓ X ∈ Ioi (-1) from (by norm_num : (-1 : ℝ) < 0).trans_le (hn X hX))]
    exact hF hX
  rw [← iteratedFDeriv_unitaryLieChamberCutoffTransform_eq μ w hw hθ φ ℓ hℓ j v F hF']
  have he : unitaryLieChamberCutoffTransform μ w φ =ᶠ[𝓝 ℓ]
      fun _ => unitaryLieChamberCutoffTransform μ w φ ℓ :=
    eventuallyEq_unitaryLieChamberCutoffTransform_negativeTrace μ w hw hθ φ hη
  simpa only [iteratedFDeriv_const_of_ne hj.ne', Pi.zero_apply, _root_.zero_apply]
    using congrArg (fun T => T v) (he.iteratedFDeriv ℝ j).eq_of_nhds

end

end Langlands.RealReductive
