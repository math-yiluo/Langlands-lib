import Langlands.Representation.RealReductive.UnitaryLieCollisionDistribution

/-! # Uniform test seminorm bounds for regular orbital derivatives -/

open Function MeasureTheory Set TopologicalSpace
open scoped BigOperators Classical ContDiff Distributions Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
private abbrev MatrixCompacts (ι : Type*) [Fintype ι] (n : ℕ) :=
  @Compacts (ProductMatrices ι n) inferInstance

open private unitaryWeightedLieOrbitalJetFixedSupport from
  Langlands.Representation.RealReductive.UnitaryLieCollisionDistribution

private def unitaryLieOrbitalJetSeminormAt
    (μ : Measure G) [μ.IsHaarMeasure] (K : MatrixCompacts ι n) {j : ℕ}
    {θ : Angles} (hθ : θ ∈ unitaryLieRegularAngles) (v : Fin j → Angles) :
    Seminorm ℂ 𝓓_{K}(A, ℂ) :=
  let a := (↑((∏ i, ‖v i‖ : ℝ)⁻¹) : ℂ)
  (normSeminorm ℂ ℂ).comp (a • unitaryWeightedLieOrbitalJetFixedSupport μ hθ v K).toLinearMap

private theorem unitaryLieOrbitalJetSeminormAt_apply
    (μ : Measure G) [μ.IsHaarMeasure] (K : MatrixCompacts ι n) {j : ℕ}
    {θ : Angles} (hθ : θ ∈ unitaryLieRegularAngles) (v : Fin j → Angles) (F : 𝓓_{K}(A, ℂ)) :
    unitaryLieOrbitalJetSeminormAt μ K hθ v F =
      (∏ i, ‖v i‖)⁻¹ * ‖iteratedFDeriv ℝ j (unitaryWeightedLieOrbital μ F) θ v‖ := by
  change ‖(↑((∏ i, ‖v i‖ : ℝ)⁻¹) : ℂ) •
      iteratedFDeriv ℝ j (unitaryWeightedLieOrbital μ F) θ v‖ = _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The supremum of the normalized regular orbital jets over a ball,
as a seminorm on tests with prescribed compact support. -/
def unitaryLieOrbitalJetSeminorm
    (μ : Measure G) [μ.IsHaarMeasure] (K : MatrixCompacts ι n) (r : ℝ) (j : ℕ) :
    Seminorm ℂ 𝓓_{K}(A, ℂ) :=
  ⨆ z : ({θ : Angles // θ ∈ unitaryLieRegularAngles ∧ ‖θ‖ ≤ r} × (Fin j → Angles)),
    unitaryLieOrbitalJetSeminormAt μ K z.1.property.1 z.2

/-- The regular orbital jet norms on a ball are bounded by finitely many
test derivative sup norms on any prescribed compact support. -/
theorem exists_uniform_unitaryWeightedLieOrbital_jet_bound
    (μ : Measure G) [μ.IsHaarMeasure] (K : MatrixCompacts ι n) {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (F : 𝓓_{K}(A, ℂ)) (B : ℝ), 0 ≤ B →
      (∀ k ≤ m, ∀ X ∈ (K : Set A), ‖iteratedFDeriv ℝ k (F : A → ℂ) X‖ ≤ B) →
      ∀ θ ∈ unitaryLieRegularAngles, ‖θ‖ ≤ r →
        ‖iteratedFDeriv ℝ j (unitaryWeightedLieOrbital μ F) θ‖ ≤ C * B := by
  let J := {θ : Angles // θ ∈ unitaryLieRegularAngles ∧ ‖θ‖ ≤ r} × (Fin j → Angles)
  let q (z : J) := unitaryLieOrbitalJetSeminormAt μ K z.1.property.1 z.2
  let P := unitaryLieOrbitalJetSeminorm μ K r j
  have hq (z : J) : Continuous (q z) := by
    let a := (↑((∏ i, ‖z.2 i‖ : ℝ)⁻¹) : ℂ)
    exact continuous_norm.comp
      (a • unitaryWeightedLieOrbitalJetFixedSupport μ z.1.property.1 z.2 K).continuous
  have hbdd : BddAbove (range q) := by
    rw [Seminorm.bddAbove_range_iff]
    intro F
    obtain ⟨B, hB, hθ⟩ :=
      exists_iteratedFDeriv_bound_unitaryWeightedLieOrbital μ F.contDiff F.hasCompactSupport hr j
    refine ⟨B, ?_⟩
    rintro _ ⟨z, rfl⟩
    change q z F ≤ B
    rw [show q z F = _ from unitaryLieOrbitalJetSeminormAt_apply μ K z.1.property.1 z.2 F]
    let d := ∏ i, ‖z.2 i‖
    change d⁻¹ * ‖iteratedFDeriv ℝ j (unitaryWeightedLieOrbital μ F) z.1.val z.2‖ ≤ B
    have hd : 0 ≤ d := by positivity
    by_cases hz : d = 0
    · simpa only [hz, inv_zero, zero_mul] using hB
    have hp : 0 < d := lt_of_le_of_ne hd (Ne.symm hz)
    rw [← div_eq_inv_mul, div_le_iff₀ hp]
    exact (ContinuousMultilinearMap.le_opNorm _ z.2).trans
      (mul_le_mul_of_nonneg_right (hθ _ z.1.property.1 z.1.property.2) hd)
  have : BaireSpace 𝓓_{K}(A, ℂ) := Langlands.Analysis.baireSpace_compactSmoothTests K
  have hP : Continuous P := by
    change Continuous ((iSup q : Seminorm ℂ 𝓓_{K}(A, ℂ)) : 𝓓_{K}(A, ℂ) → ℝ)
    rw [Seminorm.coe_iSup_eq hbdd]
    exact Seminorm.continuous_iSup q hq hbdd
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℂ A ℂ ⊤ K) P hP
  refine ⟨s.sup id, C, C.coe_nonneg, fun F B hB hF θ hθ hθr => ?_⟩
  have hPB : P F ≤ C * B :=
    (hC F).trans (mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le hB fun k hk =>
      (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ hB k F).mpr
        (hF k (Finset.le_sup (f := id) hk))) C.coe_nonneg)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  let z : J := (⟨θ, hθ, hθr⟩, v)
  let d := ∏ i, ‖v i‖
  change ‖iteratedFDeriv ℝ j (unitaryWeightedLieOrbital μ F) θ v‖ ≤ C * B * d
  have hd : 0 ≤ d := by positivity
  by_cases hz : d = 0
  · have h := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ j (unitaryWeightedLieOrbital μ F) θ) v
    simpa only [← show d = ∏ i, ‖v i‖ from rfl, hz, mul_zero] using h
  have hp : 0 < d := lt_of_le_of_ne hd (Ne.symm hz)
  have hval : q z F ≤ P F := by
    change q z F ≤ (iSup q) F
    rw [Seminorm.iSup_apply hbdd]
    exact le_ciSup (Seminorm.bddAbove_range_iff.mp hbdd F) z
  rw [show q z F = _ from unitaryLieOrbitalJetSeminormAt_apply μ K hθ v F] at hval
  exact (div_le_iff₀ hp).mp (by simpa only [← div_eq_inv_mul] using hval.trans hPB)

end

end Langlands.RealReductive
