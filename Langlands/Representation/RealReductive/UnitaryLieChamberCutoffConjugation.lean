import Langlands.Representation.RealReductive.UnitaryLieChamberCutoffTransform
import Langlands.Representation.RealReductive.UnitaryLieTraceContraction

/-!
# Conjugation of the chamber cutoff transform

Right invariance of Haar measure passes from the angular orbital integral to
its chamber collision distribution. Conjugation preserves the positive cone,
so the cutoff transform is invariant for the induced action on covectors.
The negative trace form identifies this action with conjugation of the
matrix parameter by the inverse group element.
-/

open Filter Function Langlands.Shimura MeasureTheory MeasureTheory.Measure Set
open scoped Classical ContDiff Distributions Matrix.Norms.Operator Topology

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Dual" => A →L[ℝ] ℝ
local notation "Tests" => TestFunction (E := A) ⊤ ℂ ⊤
local notation "ScalarTests" => TestFunction (E := ℝ) ⊤ ℂ ⊤

local instance : Norm (A →L[ℝ] A) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ)

open private unitaryLieMatrixConjugation_inverse productTraceForm_conjugation_shift from
  Langlands.Representation.RealReductive.UnitaryLieTraceContraction
open private exists_cutoffTest from
  Langlands.Representation.RealReductive.UnitaryLieChamberCutoffTransform

/-- Inverse conjugation as a continuous real-linear equivalence. -/
def unitaryLieMatrixConjugationEquiv (g : G) : A ≃L[ℝ] A where
  toLinearMap := (unitaryLieMatrixConjugation g).toLinearMap
  invFun := unitaryLieMatrixConjugation g⁻¹
  left_inv X := by
    change unitaryLieMatrixConjugation g⁻¹ (unitaryLieMatrixConjugation g X) = X
    simpa only [inv_inv] using unitaryLieMatrixConjugation_inverse g⁻¹ X
  right_inv := unitaryLieMatrixConjugation_inverse g
  continuous_toFun := (unitaryLieMatrixConjugation g).continuous
  continuous_invFun := (unitaryLieMatrixConjugation g⁻¹).continuous

/-- A compactly supported test pulled back along inverse conjugation. -/
def unitaryLieConjugateTest (g : G) (F : Tests) : Tests :=
  ⟨F ∘ unitaryLieMatrixConjugation g, F.contDiff.comp (unitaryLieMatrixConjugation g).contDiff,
    F.hasCompactSupport.comp_homeomorph (unitaryLieMatrixConjugationEquiv g).toHomeomorph,
    subset_univ _⟩

private theorem unitaryLieMatrixOrbitGroupIntegral_comp_conjugation (μ : Measure G)
    [IsHaarMeasure μ] (g : G) (F : A → ℂ) (X : A) :
    unitaryLieMatrixOrbitGroupIntegral μ (F ∘ unitaryLieMatrixConjugation g) X =
      unitaryLieMatrixOrbitGroupIntegral μ F X := by
  let : μ.IsMulRightInvariant := isMulRightInvariant_of_isHaarMeasure ι n p μ
  have hcomp (h : G) :
      unitaryLieMatrixConjugation g (unitaryLieMatrixConjugation h X) =
        unitaryLieMatrixConjugation (h * g) X := by
    change unitaryMatricesHom g⁻¹ *
      (unitaryMatricesHom h⁻¹ * X * unitaryMatricesHom h) * unitaryMatricesHom g =
      unitaryMatricesHom (h * g)⁻¹ * X * unitaryMatricesHom (h * g)
    simp only [_root_.mul_inv_rev, map_mul, mul_assoc]
  simpa only [unitaryLieMatrixOrbitGroupIntegral, comp_apply, hcomp] using
    (integral_mul_right_eq_self (μ := μ) (fun h : G => F (unitaryLieMatrixConjugation h X)) g)

/-- The collision distribution is invariant under conjugation of the test. -/
theorem unitaryLieChamberCollisionDistribution_conj (μ : Measure G) [IsHaarMeasure μ]
    (w : UnitaryWeylGroup ι n) (g : G) (F : Tests) :
    unitaryLieChamberCollisionDistribution μ w (unitaryLieConjugateTest g F) =
      unitaryLieChamberCollisionDistribution μ w F := by
  let H := unitaryLieConjugateTest g F
  have hweighted : unitaryWeightedLieOrbital μ H = unitaryWeightedLieOrbital μ F := by
    funext θ
    simp only [unitaryWeightedLieOrbital, ← unitaryLieMatrixOrbitGroupIntegral_torusAngleMap]
    congr 1
    exact unitaryLieMatrixOrbitGroupIntegral_comp_conjugation μ g F (torusAngleMap ι n θ)
  let : (𝓝[unitaryLieAngleChamber w] (0 : Angles)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (zero_mem_closure_unitaryLieAngleChamber w)
  have hH := tendsto_unitaryLieChamberCollisionValue μ H.contDiff H.hasCompactSupport w
  rw [hweighted] at hH
  exact tendsto_nhds_unique hH
    (tendsto_unitaryLieChamberCollisionValue μ F.contDiff F.hasCompactSupport w)

/-- Precomposing a positive covector with conjugation gives a positive covector. -/
theorem unitaryLiePositiveDualCone_comp_conjugation (g : G) {ℓ : Dual}
    (hℓ : ℓ ∈ unitaryLiePositiveDualCone p) :
    ℓ.comp (unitaryLieMatrixConjugation g) ∈ unitaryLiePositiveDualCone p := by
  obtain ⟨ε, hε, hbound⟩ := hℓ
  let M : ℝ := 1 + ‖unitaryLieMatrixConjugation g⁻¹‖
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (unitaryLieMatrixConjugation g⁻¹).opNorm_nonneg
  refine ⟨ε / M, div_pos hε hM, fun X hX => ?_⟩
  let Y := unitaryLieMatrixConjugation g X
  have hY : Y ∈ unitaryLiePositiveCone p := unitaryLieMatrixConjugation_mem_positiveCone g hX
  have hback : unitaryLieMatrixConjugation g⁻¹ Y = X := by
    simpa only [Y, inv_inv] using unitaryLieMatrixConjugation_inverse g⁻¹ X
  have hXnorm : ‖X‖ ≤ M * ‖Y‖ := calc
    ‖X‖ = ‖unitaryLieMatrixConjugation g⁻¹ Y‖ := by rw [hback]
    _ ≤ ‖unitaryLieMatrixConjugation g⁻¹‖ * ‖Y‖ := (unitaryLieMatrixConjugation g⁻¹).le_opNorm Y
    _ ≤ M * ‖Y‖ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg Y)
  change ε / M * ‖X‖ ≤ ℓ Y
  calc
    ε / M * ‖X‖ ≤ ε / M * (M * ‖Y‖) := mul_le_mul_of_nonneg_left hXnorm (by positivity)
    _ = ε * ‖Y‖ := by rw [← mul_assoc, div_mul_cancel₀ _ hM.ne']
    _ ≤ ℓ Y := hbound Y hY

theorem unitaryLiePositiveDualCone_comp_conjugation_iff (g : G) (ℓ : Dual) :
    ℓ.comp (unitaryLieMatrixConjugation g) ∈ unitaryLiePositiveDualCone p ↔
      ℓ ∈ unitaryLiePositiveDualCone p := by
  refine ⟨fun h => ?_, unitaryLiePositiveDualCone_comp_conjugation g⟩
  have he : (ℓ.comp (unitaryLieMatrixConjugation g)).comp (unitaryLieMatrixConjugation g⁻¹) = ℓ := by
    ext X
    simp only [ContinuousLinearMap.comp_apply, unitaryLieMatrixConjugation_inverse]
  simpa only [he] using unitaryLiePositiveDualCone_comp_conjugation g⁻¹ h

/-- The cutoff transform is invariant under the induced action on covectors. -/
theorem unitaryLieChamberCutoffTransform_conj (μ : Measure G) [IsHaarMeasure μ]
    (w : UnitaryWeylGroup ι n) {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w)
    (hθ : θ ∈ unitaryLiePositiveAngles p) (φ : ScalarTests) (ℓ : Dual) (g : G) :
    unitaryLieChamberCutoffTransform μ w φ (ℓ.comp (unitaryLieMatrixConjugation g)) =
      unitaryLieChamberCutoffTransform μ w φ ℓ := by
  by_cases hℓ : ℓ ∈ unitaryLiePositiveDualCone p
  · obtain ⟨F, hF⟩ := exists_cutoffTest φ ℓ hℓ
    have hFg : EqOn (unitaryLieConjugateTest g F)
        (fun X => φ (ℓ.comp (unitaryLieMatrixConjugation g) X)) (unitaryLiePositiveCone p) :=
      fun X hX => hF (unitaryLieMatrixConjugation_mem_positiveCone g hX)
    rw [unitaryLieChamberCutoffTransform_eq μ w hw hθ φ _
        (unitaryLiePositiveDualCone_comp_conjugation g hℓ) _ hFg,
      unitaryLieChamberCutoffTransform_eq μ w hw hθ φ ℓ hℓ F hF]
    exact unitaryLieChamberCollisionDistribution_conj μ w g F
  · have hg := mt (unitaryLiePositiveDualCone_comp_conjugation_iff g ℓ).mp hℓ
    simp only [unitaryLieChamberCutoffTransform, dite_eq_right hℓ, dite_eq_right hg]

/-- The covector in the matrix variable `X` given by `-Re tr(YX)`,
summed across the matrix factors. -/
def unitaryLieNegativeTraceCovector : A →L[ℝ] Dual :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (-(productTraceForm ι n)))

theorem unitaryLieNegativeTraceCovector_apply (Y X : A) :
    unitaryLieNegativeTraceCovector Y X = -productTraceForm ι n Y X := rfl

theorem unitaryLieNegativeTraceCovector_conj (g : G) (Y : A) :
    unitaryLieNegativeTraceCovector (unitaryLieMatrixConjugation g Y) =
      (unitaryLieNegativeTraceCovector Y).comp (unitaryLieMatrixConjugation g⁻¹) := by
  ext X
  simp only [unitaryLieNegativeTraceCovector_apply, ContinuousLinearMap.comp_apply,
    productTraceForm_conjugation_shift]

/-- The cutoff transform in the negative-trace parameter is conjugation invariant. -/
theorem unitaryLieChamberCutoffTransform_negativeTrace_conj
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (φ : ScalarTests) (Y : A) (g : G) :
    unitaryLieChamberCutoffTransform μ w φ
        (unitaryLieNegativeTraceCovector (unitaryLieMatrixConjugation g Y)) =
      unitaryLieChamberCutoffTransform μ w φ (unitaryLieNegativeTraceCovector Y) := by
  rw [unitaryLieNegativeTraceCovector_conj]
  exact unitaryLieChamberCutoffTransform_conj μ w hw hθ φ _ g⁻¹

end

end Langlands.RealReductive
