import Langlands.Analysis.Meromorphic.CompactJetIntegralTestNormalization
import Langlands.Analysis.Meromorphic.NestedCompactTestJetSlice

/-! # Pointwise tests for normalization of a nested jet integral -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands.Analysis

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type*} [MeasurableSpace Y]

local notation "Jet" => compactTestJetSpace (F := ℂ)

/-- The point evaluation of a scalar multiple of a Bochner integral of jets. -/
theorem compactTestJetEval_smul_integral (K : Compacts X) (q : ℕ) (x : X)
    {μ : Measure Y} {f : Y → Jet K q} (hf : Integrable f μ) (a : ℂ) :
    compactTestJetEval K q x (a • ∫ y, f y ∂μ) =
      a * ∫ y, compactTestJetEval K q x (f y) ∂μ := by
  let e : Jet K q →L[ℂ] ℂ := compactTestJetEval K q x
  have h := @ContinuousLinearMap.integral_comp_comm Y (Jet K q) ℂ _ _ ℂ _ _ _ _ _ _ _ _
    (by infer_instance) e f hf
  change e (a • ∫ y, f y ∂μ) = _
  rw [map_smul]
  exact congrArg (a * ·) h.symm

/-- A normalized nested jet operator agrees with the Bochner integral on any
input for which the corresponding scalar integral at each right point
admits a holomorphic continuation. -/
def HasCompactJetIntegralPointNormalization
    (KW : Compacts W) (KX : Compacts X) (qW qX : ℕ) (μ : Measure Y) (point : Y → W)
    (weight : ℂ → Y → ℂ) (multiplier : ℂ → ℂ) (U C : Set ℂ) : Prop :=
  ∃ B : ℂ → compactTestJetSpace (F := Jet KX qX) KW qW →L[ℂ] Jet KX qX,
    DifferentiableOn ℂ B U ∧
      (∀ s ∈ C, ∀ j : compactTestJetSpace (F := Jet KX qX) KW qW,
        Integrable (fun y => weight s y • compactTestJetEval KW qW (point y) j) μ) ∧
      ∀ j : compactTestJetSpace (F := Jet KX qX) KW qW,
        (∀ x, ∃ R : ℂ → ℂ, DifferentiableOn ℂ R U ∧
          ∀ s ∈ C, R s = multiplier s *
            ∫ y, weight s y * nestedCompactTestJetEval (F := ℂ) KW KX qW qX (point y, x) j ∂μ) →
        ∀ s ∈ C, B s j = multiplier s •
          ∫ y, weight s y • compactTestJetEval (F := Jet KX qX) KW qW (point y) j ∂μ

theorem HasCompactJetIntegralContinuation.normalize_of_point_evaluations
    {KW : Compacts W} {KX : Compacts X} {qW qX : ℕ}
    {μ : Measure Y} {point : Y → W} {weight : ℂ → Y → ℂ} {multiplier : ℂ → ℂ} {U C : Set ℂ}
    (P : Finset ℂ) {b z₀ : ℂ} (hb : b ≠ 0)
    (hU : IsOpen U) (hUc : IsPreconnected U) (hzU : z₀ ∈ U) (hzC : C ∈ 𝓝 z₀)
    (hP : ∀ a ∈ P, a ∈ U) (hCU : C ⊆ U) (hCP : ∀ s ∈ C, s ∉ P)
    (hm : DifferentiableOn ℂ multiplier U)
    (hT : HasCompactJetIntegralContinuation (Jet KX qX) KW qW μ point weight
      (fun s => b * ∏ a ∈ P, (s - a)) U C) :
    HasCompactJetIntegralPointNormalization KW KX qW qX μ point weight multiplier U C := by
  have hsep (j : Jet KX qX) (hj : ∀ x, compactTestJetEval KX qX x j = 0) : j = 0 :=
    compactTestJetEval_separates KX qX j 0 (fun x => (hj x).trans (map_zero _).symm)
  obtain ⟨B, hB, hInt, hVal⟩ := hT.normalize_of_separating_tests P hb hU hUc hzU hzC hP hCU hCP
    hm (compactTestJetEval KX qX) hsep
  refine ⟨B, hB, hInt, fun j htests => hVal j fun x => ?_⟩
  obtain ⟨R, hR, hRC⟩ := htests x
  refine ⟨R, hR, fun s hs => ?_⟩
  rw [compactTestJetEval_smul_integral KX qX x (hInt s hs j)]
  simpa only [map_smul, smul_eq_mul, nestedCompactTestJetEval, ContinuousLinearMap.comp_apply]
    using hRC s hs

end Langlands.Analysis
