import Langlands.Covering.KazhdanPatterson.KPAmbientSummandTraceStatement
import Langlands.Covering.KazhdanPatterson.KPSummandProductTraceProof
import Langlands.Covering.KazhdanPatterson.KPPositiveSummandTraceProof
import Langlands.Covering.KazhdanPatterson.KPFiniteTestRestrictionProof
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Analysis _root_.Topology
open Langlands.TraceFormula.IsotypicTrace
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.InnerProductSpace Classical

attribute [local instance] trivialCoefficientAction

open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis Langlands.TraceFormula.RestrictedTensor
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped ContDiff Manifold

attribute [local irreducible] IsTraceClass leftModulus operatorTrace

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 4000000 in
/-- Factor the compression of an ambient product and recover trace class
on the archimedean occurrence from ambient estimates. -/
theorem kpAmbientSummandTrace : KPAmbientSummandTraceStatement := by
  intro K _ _ n r _ A _ _ D σ _ _ hr hA hσ hOpen hπ ν hν _ X hX R B π H W hW hlevel
    S _ _ v hv hout G _ _ _ _ _ _ _ _ _ μ _ e hec U _ _ ρ ha hρ ι τ Γ
  let := D.adelicTopology
  let : CompleteSpace X := hX.1.completeSpace_coe
  let : CompleteSpace W := hW.2.1.completeSpace_coe
  obtain ⟨huτ, hiτ, hH, hτ, hpositive⟩ := kpPositiveSummandTrace K n r A D σ hr hA hσ hOpen hπ
    ν hν X hX W hW
  refine ⟨huτ, hiτ, hH, hτ, ?_⟩
  intro F _ _ _ π' hu' j hjj hj hn' hc' E _ _ M _ J _ _ _ μ₀ _ t L Y Q L' hL' P' T ht
  obtain ⟨hn, hc, hsep, hdis, hpv, hp, htrace⟩ := kpSummandProductTraceData K n r A D σ hr hA hσ
    hOpen hπ ν hν X hX W hW hlevel S v hv hout G μ e hec U ρ ha hρ
  have hu : ∀ b x y, ⟪π b x, π b y⟫_ℂ = ⟪x, y⟫_ℂ := fun b =>
    restrictAction_inner (kpL2RightOperator ν hν) X hX.2.2.1
      (fun a => (kpL2RightTranslate ν hν a).inner_map_map) (B b)
  have hcomm : ∀ h b, Commute (H h) (π b) := fun h b =>
    (kpCommute_archimedean_finite D h.val (B b) h.property
      (coverMap_restrictIn_compl_mem_kpFiniteAdelicCover D b)).map R
  let N := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := X) (F := X) L ∘L L
  obtain ⟨hN, hNQ, hdetect⟩ := hpositive E M J μ₀ t
  obtain ⟨heq, hZ⟩ := kpFiniteTestRestriction Γ D.RestrictedLocalCovers X F H π π' hu hu' hcomm
    j hjj hj S G μ ι U ρ ha hn hc (fun p => (hρ p).1) hsep hdis hn' hc'
    (kpOutsideLevel D.liftedLevel (Set.range v)) hp hpv N L' hN hL'
  have hQ := hdetect (hZ ht)
  refine ⟨hQ, fun f => ?_⟩
  exact (congrArg (operatorTrace (E := X)) (heq f)).trans (htrace N Q hN hNQ hQ f).2

end Langlands.KazhdanPatterson
