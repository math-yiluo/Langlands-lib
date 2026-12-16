import Langlands.Covering.KazhdanPatterson.KPLabelChamberEvaluationStatement
import Langlands.Covering.KazhdanPatterson.KPLabelManifoldGrowthProof
import Langlands.Covering.KazhdanPatterson.KPArchimedeanTestExtensionProof
import Langlands.Covering.KazhdanPatterson.KPJointLevelSubgroupProof

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open KPTraceCoverData Langlands.Automorphic Langlands.Archimedean
open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis Langlands.TraceFormula.IsotypicTrace

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open scoped Manifold ContDiff
open Langlands.Covering.CentralCover Langlands.QuotientIntegration

/-- Extend the archimedean test, then absorb the bounded remainder
in the given majorants of the selected constant terms. -/
theorem kpLabelChamberEvaluation : KPLabelChamberEvaluationStatement := by
  intro K _ _ n _ hζ C Γ
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  obtain ⟨E, e₁, e₂, e₃, e₄, hLie, hext⟩ :=
    kpArchimedeanTestExtension K n 2 _ C.datum C.levels C.proj
  refine ⟨E, e₁, e₂, e₃, e₄, hLie, ?_⟩
  intro V hv Q ν hν hfin hne B d a F R π U ι τ D σ hσ _ _ m _ t A L H W hb
  let : ∀ v, TopologicalSpace (τ v).Extension := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (τ v).Extension := fun v => (D v).isTopologicalGroup
  refine kpLabelManifoldGrowth K n hζ C V ν hν hne B d a hσ E E 𝓘(ℝ, E) m t L ?_
  let G := C.datum.cocycle.Extension
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K 2).X.hom := by
    have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin 2)).smooth
    infer_instance
  let cov := isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
  let := isHaarMeasure_coverHaarMeasure cov
  obtain ⟨k, hk, hi⟩ := hext (coverHaarMeasure cov) m (W.map C.traceFiniteMap)
    (kpJointLevelSubgroup K n hζ C V hv D L) _ t.contMDiff t.hasCompactSupport
  obtain ⟨N, hN⟩ := C.exists_traceSmooth ν hν hne
  obtain ⟨g, hg, hg'⟩ := hb N
  refine ⟨g, fun i => (hg i).2, ?_⟩
  intro z hz hfix
  let u := fun x : G => kpL2RightAction ν hν x z
  have hu (x : G) (l : W.map C.traceFiniteMap) : u (x * l.val) = u x := by
    obtain ⟨b, hb, he⟩ := l.property
    unfold u
    rw [← he, map_mul, Module.End.mul_apply, hfix b hb]
  let y := fun x : Γ => (t : Γ → ℂ) x • kpL2RightAction ν hν x.val z
  let w := ∫ x, y x ∂m
  have hw : kpTraceCoverIntegral C.datum C.levels C.proj C.rationalLift hν k z = w :=
    hi _ u hu
  obtain ⟨f, hf, he⟩ := hN k hk z
  rw [hw] at he
  have hmem : w ∈ F := by
    by_cases h : Integrable y m
    · exact NormalizedAverage.integral_mem_of_isClosed F (Submodule.isClosed_topologicalClosure _)
        h fun x => F.smul_mem _ (kpLabelSpace_invariant hν C.ε.val B d a _ _ hz)
    · unfold w
      rw [integral_undef h]
      exact F.zero_mem
  have hfix' (b) (hb : b ∈ W) : kpL2RightAction ν hν (C.traceFiniteMap b) w = w := by
    let j := kpL2RightTranslate ν hν (C.traceFiniteMap b)
    change j (∫ x, y x ∂m) = ∫ x, y x ∂m
    rw [← j.integral_comp_comm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [y]
    rw [map_smul]
    congr 1
    change kpL2RightAction ν hν (C.traceFiniteMap b) (kpL2RightAction ν hν x.val z) = _
    have hc := kpCommute_archimedean_finite C.datum x.val (C.traceFiniteMap b) x.property
      (C.traceFiniteMap_mem b)
    rw [← Module.End.mul_apply, ← map_mul, ← hc.eq, map_mul, Module.End.mul_apply, hfix b hb]
  obtain ⟨i, c, hc⟩ := hg' w hmem hfix' f hf he
  obtain ⟨b, hb, hr⟩ := H.bounded_sub_mainTerm hf
  refine ⟨f, hf.1, he, i, b + c, fun x => ?_⟩
  rw [add_mul]
  exact (norm_le_norm_sub_add (f x) (H.mainTerm f x)).trans
    (add_le_add ((hr x).trans (le_mul_of_one_le_right hb ((hg i).1 x))) (hc x))

end Langlands.KazhdanPatterson
