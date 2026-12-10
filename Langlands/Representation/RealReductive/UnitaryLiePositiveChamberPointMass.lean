import Langlands.Analysis.FixedSupportExponentialTests
import Langlands.Analysis.LocalizedDistributionPointMass
import Langlands.Representation.RealReductive.UnitaryLieChamberCutoffMoments

/-! # The collision distribution in a chamber meeting the positive cone -/

open Filter Function Langlands.Analysis Matrix MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped Classical ComplexOrder ContDiff Distributions Matrix.Norms.Operator SchwartzMap Topology

set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "Angles" => TorusAngles ι n
local notation "Dual" => A →L[ℝ] ℝ
local notation "G" => productUnitaryGroup ι n p
local notation "Tests" => TestFunction (E := A) ⊤ ℂ ⊤
local notation "ScalarTests" => TestFunction (E := ℝ) ⊤ ℂ ⊤

private local instance : FiniteDimensional ℝ A := FiniteDimensional.trans ℝ ℂ A

open private exists_cutoffTest from Langlands.Representation.RealReductive.UnitaryLieChamberCutoffTransform

private theorem exists_scalarTest_one_on_image (ℓ : Dual) (F : Tests) :
    ∃ ψ : ScalarTests, ψ 0 = 1 ∧ ∀ X ∈ tsupport F, ψ (ℓ X) = 1 := by
  have hcompact := F.hasCompactSupport.image ℓ.continuous
  obtain ⟨R, hR, hball⟩ := hcompact.isBounded.subset_ball_lt 0 (0 : ℝ)
  let b : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, lt_add_one _⟩
  let ψ : ScalarTests :=
    ⟨fun t => (b.toFun t : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff,
      b.hasCompactSupport.comp_left Complex.ofReal_zero, subset_univ _⟩
  have hψ {t : ℝ} (ht : t ∈ Metric.closedBall (0 : ℝ) R) : ψ t = 1 := by
    change (b.toFun t : ℂ) = 1
    rw [b.one_of_mem_closedBall ht, Complex.ofReal_one]
  exact ⟨ψ, hψ (Metric.mem_closedBall_self hR.le), fun X hX =>
    hψ (Metric.ball_subset_closedBall (hball ⟨X, hX, rfl⟩))⟩

private theorem unitaryLieChamberCollisionDistribution_eq_of_regularTrace
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    {η : Angles} (hη : η ∈ unitaryLieRegularPositiveTraceAngles p) (F : Tests) :
    unitaryLieChamberCollisionDistribution μ w F = F 0 *
      unitaryLieChamberCutoffCoefficient μ w
        (unitaryLieNegativeTraceCovector (torusAngleMap ι n η)) := by
  let ℓ := unitaryLieNegativeTraceCovector (torusAngleMap ι n η)
  obtain ⟨ψ, hψ0, hψ⟩ := exists_scalarTest_one_on_image ℓ F
  obtain ⟨H, hH⟩ := exists_cutoffTest ψ ℓ hη.2
  let K : Compacts A := ⟨tsupport H, H.hasCompactSupport⟩
  let χ : 𝓓_{K}(A, ℂ) := ContDiffMapSupportedIn.of_support_subset H.contDiff (subset_tsupport H)
  let T := unitaryLieChamberCollisionDistribution μ w
  let inc : 𝓓_{K}(A, ℂ) →L[ℂ] Tests := TestFunction.ofSupportedInCLM ℂ (subset_univ _)
  let TK : 𝓓_{K}(A, ℂ) →L[ℂ] ℂ := T.comp inc
  have hmoment (ξ : Dual) (j : ℕ) (hj : 0 < j) : TK
      (fixedSupportExponentialTest (Complex.ofRealCLM.contDiff.comp ξ.contDiff) χ j 0) = 0 := by
    apply unitaryLieChamberCollisionDistribution_eq_zero_of_cutoffMoment μ w hw hθ hη ψ hj
      (fun _ => ξ)
    intro X hX
    change fixedSupportExponentialTest (Complex.ofRealCLM.contDiff.comp ξ.contDiff) χ j 0 X =
      (∏ i : Fin j, (ξ X : ℂ)) * ψ (ℓ X)
    simp only [fixedSupportExponentialTest_apply, Function.comp_apply, Complex.ofRealCLM_apply,
      zero_mul, Complex.exp_zero, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show χ X = H X from rfl, hH hX]
  have hwave (ξ : Dual) : compactPlaneWaveEvaluation (subset_univ _) T χ ξ = T H :=
    fixedSupportPlaneWave_pairing_eq_of_moments χ TK ξ (hmoment ξ)
  let f : 𝓢(A, ℂ) := F.hasCompactSupport.toSchwartzMap F.contDiff
  have hlocal : compactLocalizedDistribution (subset_univ _) T χ f = T F := by
    apply unitaryLieChamberCollisionDistribution_eq_of_eqOn_positiveCone μ w hw hθ
    intro X hX
    change compactSchwartzTestMultiplier χ f X = F X
    rw [compactSchwartzTestMultiplier_apply]
    change H X * F X = F X
    by_cases h : X ∈ tsupport F
    · rw [show H X = ψ (ℓ X) from hH hX, hψ X h, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]
  have hcoef : T H = unitaryLieChamberCutoffCoefficient μ w ℓ := calc
    _ = unitaryLieChamberCutoffTransform μ w ψ ℓ :=
      (unitaryLieChamberCutoffTransform_eq μ w hw hθ ψ ℓ hη.2 H hH).symm
    _ = _ := by
      rw [unitaryLieChamberCutoffTransform_eq_apply_zero_mul_coefficient μ w hw hθ ψ ℓ hη.2,
        hψ0, one_mul]
  have hmain := compactLocalizedDistribution_eq_apply_zero_of_planeWave T χ (T H) hwave f
  rw [hlocal, hcoef] at hmain
  exact hmain

/-- The point-mass coefficient in a chamber meeting the positive angle cone,
    measured with the cone trace cutoff. -/
def unitaryLiePositiveChamberMass (μ : Measure G) [IsHaarMeasure μ]
    (w : UnitaryWeylGroup ι n) : ℂ :=
  unitaryLieChamberCutoffCoefficient μ w (unitaryLieConeTrace p)

/-- Every cutoff coefficient on the positive dual cone equals the mass of
    the positive chamber. -/
theorem unitaryLieChamberCutoffCoefficient_eq_positiveChamberMass
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (ℓ : Dual) (hℓ : ℓ ∈ unitaryLiePositiveDualCone p) :
    unitaryLieChamberCutoffCoefficient μ w ℓ = unitaryLiePositiveChamberMass μ w := by
  obtain ⟨η, hη⟩ := exists_unitaryLieRegularPositiveTraceAngles (n := n) p
  let m := unitaryLieNegativeTraceCovector (torusAngleMap ι n η)
  let L := unitaryLieConeTrace (n := n) p
  obtain ⟨ψ, hψ0, _⟩ := exists_scalarTest_one_on_image ℓ (0 : Tests)
  have hzero : (0 : A) ∈ unitaryLiePositiveCone p := by
    intro i
    simpa [unitaryLieHermitianCoordinate] using
      (Matrix.PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℂ).PosSemidef)
  have h (q : Dual) (hq : q ∈ unitaryLiePositiveDualCone p) :
      unitaryLieChamberCutoffCoefficient μ w q = unitaryLieChamberCutoffCoefficient μ w m := by
    obtain ⟨H, hH⟩ := exists_cutoffTest ψ q hq
    have h0 : H 0 = 1 := by simpa [map_zero, hψ0] using hH hzero
    have hC := unitaryLieChamberCutoffTransform_eq μ w hw hθ ψ q hq H hH
    rw [unitaryLieChamberCutoffTransform_eq_apply_zero_mul_coefficient μ w hw hθ ψ q hq,
      hψ0, one_mul, unitaryLieChamberCollisionDistribution_eq_of_regularTrace μ w hw hθ hη H,
      h0, one_mul] at hC
    exact hC
  exact (h ℓ hℓ).trans (h L (unitaryLieConeTrace_mem_positiveDualCone p)).symm

/-- In a chamber meeting the positive angle cone, the collision distribution is
    evaluation at the origin times the cone trace cutoff coefficient. -/
theorem unitaryLieChamberCollisionDistribution_eq_positiveChamberMass
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (F : Tests) :
    unitaryLieChamberCollisionDistribution μ w F = F 0 * unitaryLiePositiveChamberMass μ w := by
  obtain ⟨η, hη⟩ := exists_unitaryLieRegularPositiveTraceAngles (n := n) p
  rw [unitaryLieChamberCollisionDistribution_eq_of_regularTrace μ w hw hθ hη F,
    unitaryLieChamberCutoffCoefficient_eq_positiveChamberMass μ w hw hθ _ hη.2]

/-- The collision derivative in a positive chamber tends to its point-mass pairing. -/
theorem tendsto_unitaryLiePositiveChamberMass
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (F : Tests) :
    Tendsto (collisionDerivative ι n (0 : Angles) (unitaryWeightedLieOrbital μ F))
      (𝓝[unitaryLieAngleChamber w] 0) (𝓝 (F 0 * unitaryLiePositiveChamberMass μ w)) := by
  rw [← unitaryLieChamberCollisionDistribution_eq_positiveChamberMass μ w hw hθ F,
    unitaryLieChamberCollisionDistribution_apply]
  exact tendsto_unitaryLieChamberCollisionValue μ F.contDiff F.hasCompactSupport w

end

end Langlands.RealReductive
