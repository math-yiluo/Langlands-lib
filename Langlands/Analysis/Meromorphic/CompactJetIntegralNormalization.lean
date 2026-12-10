import Langlands.Analysis.Meromorphic.CompactJetIntegralComposition
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Holomorphic normalization of compact jet integrals -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis

/-- Division by distinct linear factors in operator norm. The quotient identity
holds at each input on which the numerator vanishes at every root. -/
theorem exists_differentiableOn_prod_sub_smul_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (P : Finset ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hP : ∀ a ∈ P, a ∈ U) {A : ℂ → E →L[ℂ] F} (hA : DifferentiableOn ℂ A U) :
    ∃ B : ℂ → E →L[ℂ] F, DifferentiableOn ℂ B U ∧
      ∀ x : E, (∀ a ∈ P, A a x = 0) →
        ∀ s ∈ U, (∏ a ∈ P, (s - a)) • B s x = A s x := by
  classical
  induction P using Finset.induction_on generalizing A with
  | empty => exact ⟨A, hA, by simp⟩
  | insert a P ha ih =>
    let D := dslope A a
    have hD : DifferentiableOn ℂ D U :=
      (Complex.differentiableOn_dslope (hU.mem_nhds (hP a (Finset.mem_insert_self _ _)))).mpr hA
    obtain ⟨B, hB, hB_apply⟩ := ih (fun z hz => hP z (Finset.mem_insert_of_mem hz)) hD
    refine ⟨B, hB, fun x hx s hs => ?_⟩
    have hD_apply (z : ℂ) : (z - a) • D z x = A z x := by
      simpa only [D, smul_apply, sub_apply, hx a (Finset.mem_insert_self _ _), sub_zero] using
        congrArg (fun T : E →L[ℂ] F => T x) (sub_smul_dslope A a z)
    have hD_zero (z : ℂ) (hz : z ∈ P) : D z x = 0 := by
      have hza : z - a ≠ 0 := sub_ne_zero.mpr fun h => ha (h ▸ hz)
      exact Or.resolve_left
        (smul_eq_zero.mp ((hD_apply z).trans (hx z (Finset.mem_insert_of_mem hz)))) hza
    rw [Finset.prod_insert ha, mul_smul, hB_apply x hD_zero s hs, hD_apply s]

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Y : Type*} [MeasurableSpace Y]

/-- A compact jet integral with a holomorphic operator family that realizes
the normalized holomorphic continuation of every jet for which it exists. -/
def HasCompactJetIntegralNormalization (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    (K : Compacts W) (q : ℕ) (μ : Measure Y) (point : Y → W)
    (weight : ℂ → Y → ℂ) (multiplier : ℂ → ℂ) (U C : Set ℂ) : Prop :=
  ∃ B : ℂ → compactTestJetSpace (F := F) K q →L[ℂ] F,
    DifferentiableOn ℂ B U ∧
      (∀ s ∈ C, ∀ j : compactTestJetSpace (F := F) K q,
        Integrable (fun y => weight s y • compactTestJetEval K q (point y) j) μ) ∧
      ∀ (j : compactTestJetSpace (F := F) K q) (R : ℂ → F),
        DifferentiableOn ℂ R U →
        (∀ s ∈ C, R s = multiplier s • ∫ y, weight s y • compactTestJetEval K q (point y) j ∂μ) →
        EqOn (fun s => B s j) R U

/-- An operator-norm continuation with distinct linear pole factors yields
a holomorphic operator family for the normalized jet integrals. -/
theorem HasCompactJetIntegralContinuation.normalize {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    {K : Compacts W} {q : ℕ} {μ : Measure Y} {point : Y → W} {weight : ℂ → Y → ℂ}
    {multiplier : ℂ → ℂ} {U C : Set ℂ} (P : Finset ℂ) {b z₀ : ℂ} (hb : b ≠ 0)
    (hU : IsOpen U) (hUc : IsPreconnected U) (hzU : z₀ ∈ U) (hzC : C ∈ 𝓝 z₀)
    (hzP : z₀ ∉ P) (hP : ∀ a ∈ P, a ∈ U)
    (hm : DifferentiableOn ℂ multiplier U)
    (hT : HasCompactJetIntegralContinuation F K q μ point weight
      (fun s => b * ∏ a ∈ P, (s - a)) U C) :
    HasCompactJetIntegralNormalization F K q μ point weight multiplier U C := by
  obtain ⟨T, hTD, hTI⟩ := hT
  let d (s : ℂ) := ∏ a ∈ P, (s - a)
  let A (s : ℂ) := (b⁻¹ * multiplier s) • T s
  have hd : Differentiable ℂ d :=
    Differentiable.fun_finsetProd fun a _ => differentiable_id.sub_const a
  have hA : DifferentiableOn ℂ A U := by
    unfold A
    exact (hm.const_mul b⁻¹).fun_smul (f := T) hTD
  obtain ⟨B, hB, hB_apply⟩ := exists_differentiableOn_prod_sub_smul_apply P hU hP hA
  refine ⟨B, hB, fun s hs j => (hTI s hs j).1, fun j R hR hRC => ?_⟩
  have h_eq : EqOn (fun s => A s j) (fun s => d s • R s) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((hA.clm_apply (differentiableOn_const j)).analyticOnNhd hU)
      ((hd.differentiableOn.fun_smul hR).analyticOnNhd hU) hUc hzU ?_
    filter_upwards [hzC] with s hs
    change (b⁻¹ * multiplier s) • T s j = d s • R s
    rw [(hTI s hs j).2, hRC s hs, ← mul_smul, ← mul_smul]
    change ((b⁻¹ * multiplier s) * (b * d s)) • _ = (d s * multiplier s) • _
    congr 1
    calc
      _ = (b⁻¹ * b) * (d s * multiplier s) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hb, one_mul]
  have h_zero (a : ℂ) (ha : a ∈ P) : A a j = 0 := by
    have hda : d a = 0 := Finset.prod_eq_zero ha (sub_self a)
    simpa only [hda, zero_smul] using h_eq (hP a ha)
  have hdz : d z₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr fun h => hzP (h ▸ ha)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((hB.clm_apply (differentiableOn_const j)).analyticOnNhd hU) (hR.analyticOnNhd hU) hUc hzU ?_
  filter_upwards [hU.mem_nhds hzU, hd.continuous.continuousAt.eventually_ne hdz] with s hs hds
  exact (smul_right_injective F hds) ((hB_apply j h_zero s hs).trans (h_eq hs))

end Langlands.Analysis
