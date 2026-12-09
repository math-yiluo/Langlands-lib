import Langlands.Analysis.FixedSupportTestDerivative
import Langlands.Representation.RealReductive.UnitaryLieCollisionDistribution
import Langlands.Representation.RealReductive.UnitaryLiePositiveDualCone
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# A cutoff transform of the chamber collision distribution

Positive linear functionals pull scalar tests back to compact parts of the
positive cone. A common cutoff on a neighborhood of a covector allows the
resulting distribution pairing to be differentiated along lines.
-/

open Filter Function Langlands.Analysis MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped Classical ContDiff Distributions Matrix.Norms.Operator Topology

set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Dual" => A →L[ℝ] ℝ
local notation "Tests" => TestFunction (E := A) ⊤ ℂ ⊤
local notation "ScalarTests" => TestFunction (E := ℝ) ⊤ ℂ ⊤

private def cutoffSupport (χ : ContDiffBump (0 : A)) : Compacts A :=
  ⟨Metric.closedBall 0 χ.rOut, isCompact_closedBall _ _⟩

private def cutoffTest (χ : ContDiffBump (0 : A)) {f : A → ℂ} (hf : ContDiff ℝ ∞ f) :
    𝓓_{cutoffSupport χ}(A, ℂ) :=
  ContDiffMapSupportedIn.of_support_subset (χ.contDiff.smul hf) (fun X hX => by
    change χ.toFun X • f X ≠ 0 at hX
    have hχ : X ∈ support χ.toFun :=
      fun h => hX (by rw [h, zero_smul])
    rw [χ.support_eq] at hχ
    exact Metric.ball_subset_closedBall hχ)

/-- A common bump equals one on the part of the positive cone seen by the scalar
test for every covector in a neighborhood of the given positive covector. -/
theorem exists_unitaryLieChamberCutoffBump (φ : ScalarTests) (ℓ : Dual)
    (hℓ : ℓ ∈ unitaryLiePositiveDualCone p) :
    ∃ (U : Set Dual) (χ : ContDiffBump (0 : A)), IsOpen U ∧ ℓ ∈ U ∧
      ∀ k ∈ U, ∀ X ∈ unitaryLiePositiveCone p, k X ∈ tsupport φ → χ.toFun X = 1 := by
  obtain ⟨U, ε, hU, hℓU, hε, hbound⟩ := exists_unitaryLiePositiveDualCone_uniform ℓ hℓ
  obtain ⟨R, hR, hsupport⟩ := φ.hasCompactSupport.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  let χ : ContDiffBump (0 : A) :=
    ⟨R / ε, R / ε + 1, div_pos hR hε, lt_add_one _⟩
  refine ⟨U, χ, hU, hℓU, fun k hk X hX hφ => χ.one_of_mem_closedBall ?_⟩
  have hnorm : ‖k X‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hsupport hφ
  have hx : ‖X‖ ≤ R / ε := (le_div_iff₀ hε).2 <|
    (mul_comm ‖X‖ ε).le.trans ((hbound k hk X hX).trans ((le_abs_self _).trans hnorm))
  simpa only [χ, Metric.mem_closedBall, dist_zero_right] using hx

private theorem cutoff_smul_eq_of_mem (φ : ScalarTests) (k : Dual)
    {χ : ContDiffBump (0 : A)} {X : A} (hχ : k X ∈ tsupport φ → χ.toFun X = 1) :
    χ.toFun X • φ (k X) = φ (k X) := by
  by_cases hx : k X ∈ tsupport φ
  · rw [hχ hx, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]

private theorem exists_cutoffTest (φ : ScalarTests) (ℓ : Dual)
    (hℓ : ℓ ∈ unitaryLiePositiveDualCone p) :
    ∃ F : Tests, EqOn F (fun X => φ (ℓ X)) (unitaryLiePositiveCone p) := by
  obtain ⟨U, χ, _, hℓU, hχ⟩ := exists_unitaryLieChamberCutoffBump φ ℓ hℓ
  refine ⟨TestFunction.ofSupportedIn (subset_univ _)
    (cutoffTest χ (φ.contDiff.comp ℓ.contDiff)), fun X hX => ?_⟩
  exact cutoff_smul_eq_of_mem φ ℓ (hχ ℓ hℓU X hX)

/-- In a chamber meeting the positive angle cone, the cutoff pairing depends
only on the restriction of the test to the positive semidefinite cone. -/
theorem unitaryLieChamberCollisionDistribution_eq_of_eqOn_positiveCone
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : TorusAngles ι n} (hw : θ ∈ unitaryLieAngleChamber w)
    (hθ : θ ∈ unitaryLiePositiveAngles p) {F H : Tests}
    (hFH : EqOn F H (unitaryLiePositiveCone p)) :
    unitaryLieChamberCollisionDistribution μ w F =
      unitaryLieChamberCollisionDistribution μ w H := by
  let T := unitaryLieChamberCollisionDistribution μ w
  have hz : T (F - H) = 0 := by
    rw [unitaryLieChamberCollisionDistribution_apply]
    exact unitaryLieChamberCollisionValue_eq_zero_of_vanishesOn_positiveCone μ
      (F - H).contDiff (F - H).hasCompactSupport w hw hθ (fun X hX =>
        sub_eq_zero.mpr (hFH hX))
  exact sub_eq_zero.mp ((map_sub T F H).symm.trans hz)

/-- Pair the chamber distribution with a cutoff of the pullback of a scalar
test. The function is extended by zero off the positive dual cone. -/
def unitaryLieChamberCutoffTransform (μ : Measure G) [IsHaarMeasure μ]
    (w : UnitaryWeylGroup ι n) (φ : ScalarTests) (ℓ : Dual) : ℂ :=
  if hℓ : ℓ ∈ unitaryLiePositiveDualCone p then
    unitaryLieChamberCollisionDistribution μ w (exists_cutoffTest φ ℓ hℓ).choose
  else 0

theorem unitaryLieChamberCutoffTransform_eq (μ : Measure G) [IsHaarMeasure μ]
    (w : UnitaryWeylGroup ι n) {θ : TorusAngles ι n}
    (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (φ : ScalarTests) (ℓ : Dual) (hℓ : ℓ ∈ unitaryLiePositiveDualCone p)
    (F : Tests) (hF : EqOn F (fun X => φ (ℓ X)) (unitaryLiePositiveCone p)) :
    unitaryLieChamberCutoffTransform μ w φ ℓ = unitaryLieChamberCollisionDistribution μ w F := by
  rw [unitaryLieChamberCutoffTransform, dite_eq_left hℓ]
  exact unitaryLieChamberCollisionDistribution_eq_of_eqOn_positiveCone μ w hw hθ
    ((exists_cutoffTest φ ℓ hℓ).choose_spec.trans hF.symm)

theorem continuousOn_unitaryLieChamberCutoffTransform
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : TorusAngles ι n} (hw : θ ∈ unitaryLieAngleChamber w)
    (hθ : θ ∈ unitaryLiePositiveAngles p) (φ : ScalarTests) :
    ContinuousOn (unitaryLieChamberCutoffTransform μ w φ) (unitaryLiePositiveDualCone p) := by
  intro ℓ hℓ
  obtain ⟨U, χ, hU, hℓU, hχ⟩ := exists_unitaryLieChamberCutoffBump φ ℓ hℓ
  let F (k : Dual) := cutoffTest χ (φ.contDiff.comp k.contDiff)
  let H (q : Dual × A) := χ.toFun q.2 • φ (q.1 q.2)
  have hH : ContDiff ℝ ∞ H :=
    (χ.contDiff.comp contDiff_snd).smul (φ.contDiff.comp (contDiff_fst.clm_apply contDiff_snd))
  let inc : 𝓓_{cutoffSupport χ}(A, ℂ) →L[ℂ] Tests :=
    TestFunction.ofSupportedInCLM ℂ (subset_univ _)
  let T := unitaryLieChamberCollisionDistribution μ w ∘L inc
  have hc : ContinuousOn (fun k => T (F k)) U :=
    T.continuous.comp_continuousOn (continuousOn_fixedSupportTestFamily hH F (fun _ _ _ => rfl))
  have he : (fun k => T (F k)) =ᶠ[𝓝[unitaryLiePositiveDualCone p] ℓ]
      unitaryLieChamberCutoffTransform μ w φ := by
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hℓU), eventually_mem_nhdsWithin] with k hk hkp
    exact (unitaryLieChamberCutoffTransform_eq μ w hw hθ φ k hkp (inc (F k))
      (fun X hX => cutoff_smul_eq_of_mem φ k (hχ k hk X hX))).symm
  have hv := (hc ℓ hℓU).continuousAt (hU.mem_nhds hℓU)
  exact hv.continuousWithinAt.congr_of_eventuallyEq_of_mem he.symm hℓ

/-- The derivative in direction `m` pairs the distribution with a test
representing \(m(X)\phi'(\ell(X))\) on the positive cone. -/
theorem hasDerivAt_unitaryLieChamberCutoffTransform
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : TorusAngles ι n} (hw : θ ∈ unitaryLieAngleChamber w)
    (hθ : θ ∈ unitaryLiePositiveAngles p) (φ : ScalarTests) (ℓ m : Dual)
    (hℓ : ℓ ∈ unitaryLiePositiveDualCone p) :
    ∃ g : Tests, EqOn g (fun X => m X • deriv φ (ℓ X)) (unitaryLiePositiveCone p) ∧
      HasDerivAt (fun t : ℝ => unitaryLieChamberCutoffTransform μ w φ (ℓ + t • m))
        (unitaryLieChamberCollisionDistribution μ w g) 0 := by
  obtain ⟨U, χ, hU, hℓU, hχ⟩ := exists_unitaryLieChamberCutoffBump φ ℓ hℓ
  let k (t : ℝ) := ℓ + t • m
  have hk : ContDiff ℝ ∞ k := contDiff_const.add (contDiff_id.smul contDiff_const)
  let s := k ⁻¹' (U ∩ unitaryLiePositiveDualCone p)
  have hs : IsOpen s := (hU.inter (isOpen_unitaryLiePositiveDualCone p)).preimage hk.continuous
  have h0 : (0 : ℝ) ∈ s := by simpa [s, k] using And.intro hℓU hℓ
  let H (q : ℝ × A) := χ.toFun q.2 • φ (k q.1 q.2)
  have hH : ContDiff ℝ ∞ H := (χ.contDiff.comp contDiff_snd).smul
    (φ.contDiff.comp ((hk.comp contDiff_fst).clm_apply contDiff_snd))
  let F (t : ℝ) := cutoffTest χ (φ.contDiff.comp (k t).contDiff)
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp φ.contDiff).2
  let g := cutoffTest χ (m.contDiff.smul (hφ'.comp ℓ.contDiff))
  have hg (X : A) : g X = fderiv ℝ H (0, X) (1, 0) := by
    have ht : HasDerivAt (fun t : ℝ => ℓ X + t * m X) (m X) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (m X)).const_add (ℓ X)
    have hφ : HasDerivAt φ (deriv φ (ℓ X)) (ℓ X + 0 * m X) := by
      simpa using ((contDiff_infty_iff_deriv.mp φ.contDiff).1 (ℓ X)).hasDerivAt
    have hp : HasDerivAt (fun t : ℝ => H (t, X)) (g X) 0 := by
      have h := (hφ.scomp 0 ht).const_smul (χ.toFun X)
      simpa [H, k, g, cutoffTest, Function.comp_def, smul_eq_mul, Pi.smul_def] using h
    have hline : HasDerivAt (fun t : ℝ => (t, X)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
    have hD : HasFDerivAt H (fderiv ℝ H (0, X)) (0, X) :=
      (hH.differentiable (by simp) (0, X)).hasFDerivAt
    have hcomp := hD.comp_hasDerivAt 0 hline
    exact hp.unique hcomp
  let inc : 𝓓_{cutoffSupport χ}(A, ℂ) →L[ℂ] Tests :=
    TestFunction.ofSupportedInCLM ℂ (subset_univ _)
  let T := unitaryLieChamberCollisionDistribution μ w ∘L inc
  refine ⟨inc g, fun X hX => ?_, ?_⟩
  · change χ.toFun X • (m X • deriv φ (ℓ X)) = m X • deriv φ (ℓ X)
    by_cases h : ℓ X ∈ tsupport φ
    · rw [hχ ℓ hℓU X hX h, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => h (tsupport_deriv_subset h')), smul_zero,
        smul_zero]
  · have hd := hasDerivAt_fixedSupportTestFamily hs h0 hH F (fun _ _ _ => rfl) g hg
      (T.restrictScalars ℝ)
    apply hd.congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds h0] with t ht
    exact unitaryLieChamberCutoffTransform_eq μ w hw hθ φ (k t) ht.2 (inc (F t))
      (fun X hX => cutoff_smul_eq_of_mem φ (k t) (hχ (k t) ht.1 X hX))

end

end Langlands.RealReductive
