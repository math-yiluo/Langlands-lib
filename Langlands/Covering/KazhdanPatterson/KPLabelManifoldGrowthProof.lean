import Langlands.Covering.KazhdanPatterson.KPLabelManifoldGrowthStatement
import Langlands.Covering.KazhdanPatterson.KPTraceCoverSmoothing
import Langlands.Analysis.HilbertSchmidtCountableBounds
import Langlands.Analysis.HilbertSchmidtEvaluationConverseProof

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open KPTraceCoverData Langlands.Automorphic Langlands.Archimedean
open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis Langlands.TraceFormula.IsotypicTrace

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem evaluation_growth {Q : Type} [TopologicalSpace Q] [MeasurableSpace Q]
    {ν : Measure Q} [ν.IsOpenPosMeasure]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    {σ : Γ →* (F →L[ℂ] F)} (hσ : IsContinuousRepresentation σ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type} [TopologicalSpace M]
    {J : ModelWithCorners ℝ E M} [ChartedSpace M Γ]
    (m : Measure Γ) [IsFiniteMeasureOnCompacts m] (t : ManifoldTestFunction J Γ)
    (j : F →L[ℂ] Lp ℂ 2 ν) (S : Submodule ℂ F) [CompleteSpace S]
    (g : ℕ → Q → ℝ) (hg : ∀ i, Continuous (g i) ∧ Integrable (fun x => g i x ^ 2) ν)
    (hb : ∀ z : S, ∃ f : Q → ℂ, Continuous f ∧
      ((∫ b : Γ, (t : Γ → ℂ) b • j (σ b z.val) ∂m : Lp ℂ 2 ν) : Q → ℂ) =ᵐ[ν] f ∧
      ∃ (i : ℕ) (c : ℝ), ∀ x, ‖f x‖ ≤ c * ‖g i x‖) :
    ∃ (k : Q → F →L[ℂ] ℂ) (g : Q → ℝ), Integrable g ν ∧
      (∀ z ∈ S, (j (integratedManifoldTestAction J σ hσ m t z) : Q → ℂ) =ᵐ[ν] fun x => k x z) ∧
      (∀ᵐ x ∂ν, ‖k x‖ ^ 2 ≤ g x) := by
  apply IsHilbertSchmidt.evaluationOn (A := j ∘L integratedManifoldTestAction J σ hσ m t) (W := S)
  apply HasCountableL2Bounds.isHilbertSchmidt
  refine hasCountableL2Bounds_of_growth _ g hg ?_
  intro z
  have h : Continuous (fun b => σ b z.val) := hσ.comp (continuous_id.prodMk continuous_const)
  have hi : Integrable (fun b => (t : Γ → ℂ) b • σ b z.val) m :=
    (t.contMDiff.continuous.smul h).integrable_of_hasCompactSupport t.hasCompactSupport.smul_right
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, integratedManifoldTestAction_apply]
  rw [← j.integral_comp_comm hi]
  simp only [map_smul]
  exact hb z

/-- Apply Hilbert–Schmidt smoothing to the joint fixed subspace and
extend its evaluations to the whole label space. -/
theorem kpLabelManifoldGrowth : KPLabelManifoldGrowthStatement := by
  intro K _ _ n _ hζ C V ν hν hne B d a F R π U ι G _ _ Γ σ hσ E _ _ M _ J _ _ _ m _ t Q A
    L W hg
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let : ν.IsOpenPosMeasure := kpTrace_openPosMeasure C.datum C.levels C.proj C.rationalLift hν hne
  let S := fixedSpace π W
  obtain ⟨g, hc, hb⟩ := hg
  refine evaluation_growth hσ m t F.subtypeL S g hc ?_
  intro z
  exact hb z.val.val z.val.property fun b hbw => congrArg Subtype.val (mem_fixedSpace.mp z.property b hbw)

end Langlands.KazhdanPatterson
