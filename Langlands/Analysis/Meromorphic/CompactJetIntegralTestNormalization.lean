import Langlands.Analysis.Meromorphic.CompactJetIntegralNormalization

/-! # Compact jet integral normalization by scalar tests -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Y : Type*} [MeasurableSpace Y]

/-- A compact jet integral with a holomorphic operator family that agrees with
the normalized integral on inputs admitting holomorphic scalar tests. -/
def HasCompactJetIntegralTestNormalization {F ι : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    (L : ι → F →L[ℂ] ℂ) (K : Compacts W) (q : ℕ) (μ : Measure Y) (point : Y → W)
    (weight : ℂ → Y → ℂ) (multiplier : ℂ → ℂ) (U C : Set ℂ) : Prop :=
  ∃ B : ℂ → compactTestJetSpace (F := F) K q →L[ℂ] F,
    DifferentiableOn ℂ B U ∧
      (∀ s ∈ C, ∀ j : compactTestJetSpace (F := F) K q,
        Integrable (fun y => weight s y • compactTestJetEval K q (point y) j) μ) ∧
      ∀ j : compactTestJetSpace (F := F) K q,
        (∀ i, ∃ R : ℂ → ℂ, DifferentiableOn ℂ R U ∧
          ∀ s ∈ C, R s = L i
            (multiplier s • ∫ y, weight s y • compactTestJetEval K q (point y) j ∂μ)) →
        ∀ s ∈ C, B s j = multiplier s • ∫ y, weight s y • compactTestJetEval K q (point y) j ∂μ

/-- A cleared compact jet integral gives a single holomorphic operator family
on all inputs whose normalized integrals continue under every separating test. -/
theorem HasCompactJetIntegralContinuation.normalize_of_separating_tests {F ι : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    {K : Compacts W} {q : ℕ} {μ : Measure Y} {point : Y → W} {weight : ℂ → Y → ℂ}
    {multiplier : ℂ → ℂ} {U C : Set ℂ} (P : Finset ℂ) {b z₀ : ℂ} (hb : b ≠ 0)
    (hU : IsOpen U) (hUc : IsPreconnected U) (hzU : z₀ ∈ U) (hzC : C ∈ 𝓝 z₀)
    (hP : ∀ a ∈ P, a ∈ U) (hCU : C ⊆ U) (hCP : ∀ s ∈ C, s ∉ P)
    (hm : DifferentiableOn ℂ multiplier U) (L : ι → F →L[ℂ] ℂ)
    (hL : ∀ x : F, (∀ i, L i x = 0) → x = 0)
    (hT : HasCompactJetIntegralContinuation F K q μ point weight
      (fun s => b * ∏ a ∈ P, (s - a)) U C) :
    HasCompactJetIntegralTestNormalization L K q μ point weight multiplier U C := by
  obtain ⟨T, hTD, hTI⟩ := hT
  let d (s : ℂ) := ∏ a ∈ P, (s - a)
  let A (s : ℂ) := (b⁻¹ * multiplier s) • T s
  have hd : Differentiable ℂ d :=
    Differentiable.fun_finsetProd fun a _ => differentiable_id.sub_const a
  have hA : DifferentiableOn ℂ A U := by
    unfold A
    exact (hm.const_mul b⁻¹).fun_smul (f := T) hTD
  obtain ⟨B, hB, hB_apply⟩ := exists_differentiableOn_prod_sub_smul_apply P hU hP hA
  refine ⟨B, hB, fun s hs j => (hTI s hs j).1, fun j htests => ?_⟩
  let I (s : ℂ) := multiplier s • ∫ y, weight s y • compactTestJetEval K q (point y) j ∂μ
  have hAI (s : ℂ) (hs : s ∈ C) : A s j = d s • I s := by
    change (b⁻¹ * multiplier s) • T s j = d s • (multiplier s • _)
    rw [(hTI s hs j).2, ← mul_smul, ← mul_smul]
    change ((b⁻¹ * multiplier s) * (b * d s)) • _ = (d s * multiplier s) • _
    congr 1
    calc
      _ = (b⁻¹ * b) * (d s * multiplier s) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hb, one_mul]
  have htest (i : ι) : ∃ R : ℂ → ℂ, EqOn (fun s => L i (A s j)) (fun s => d s • R s) U := by
    obtain ⟨R, hR, hRI⟩ := htests i
    refine ⟨R, AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (((L i).differentiable.comp_differentiableOn
        (hA.clm_apply (differentiableOn_const j))).analyticOnNhd hU)
      ((hd.differentiableOn.fun_smul hR).analyticOnNhd hU) hUc hzU ?_⟩
    filter_upwards [hzC] with s hs
    rw [hAI s hs, map_smul]
    exact congrArg (d s • ·) (hRI s hs).symm
  have h_zero (a : ℂ) (ha : a ∈ P) : A a j = 0 := by
    apply hL (A a j)
    intro i
    obtain ⟨R, hR⟩ := htest i
    have hda : d a = 0 := Finset.prod_eq_zero ha (sub_self a)
    simpa only [hda, zero_smul] using hR (hP a ha)
  intro s hs
  have hds : d s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha =>
    sub_ne_zero.mpr fun h => hCP s hs (h ▸ ha)
  exact (smul_right_injective F hds) ((hB_apply j h_zero s (hCU hs)).trans (hAI s hs))

end Langlands.Analysis
