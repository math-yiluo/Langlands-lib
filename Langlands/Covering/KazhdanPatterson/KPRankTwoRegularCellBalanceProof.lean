import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularCellBalanceStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularWordPeriodSingleAverageProof
import Langlands.Covering.KazhdanPatterson.KPOrdinaryWordCellProof
import Langlands.Covering.KazhdanPatterson.KPCoverWordCellProof

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial RankTwoMoments Filter
open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open _root_.AlgebraicGeometry
open scoped Classical _root_.Topology CompactlySupported CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
attribute [local irreducible] family

open GlobalClassFieldTheory.Reciprocity IsDedekindDomain HarmonicAnalysis KPTraceCoverData
open NumberField hiding FinitePlace InfinitePlace
open NormalizedTwoCocycle.Extension (inl)
open Langlands.Global.ArchimedeanGL
open scoped NNReal
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

open Langlands.Automorphic Langlands.Analysis Langlands.Analysis.OperatorIdeals
open DiscreteHeckeIsolation GeneralLinearLocalChart Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
private local instance (K : Type) [Field K] [NumberField K] (v : Global.FinitePlace K) :
    TotallyDisconnectedSpace (PlaceGroupPoints K
      (GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)) (.inr v)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K 1 v

attribute [local irreducible] IsTraceClass leftModulus operatorTrace

private theorem subtract_cell_limits {O C L₀ L₁ : ℝ → ℂ} {M N s B d₀ d₁ : ℂ}
    (hg : Tendsto (fun r : ℝ => O r - N * C r - (r : ℂ) * s) atTop (𝓝 B))
    (ho : Tendsto (fun r => O r - M * L₀ r) atTop (𝓝 d₀))
    (hc : Tendsto (fun r => C r - L₁ r) atTop (𝓝 d₁)) :
    Tendsto (fun r : ℝ => M * L₀ r - N * L₁ r - (r : ℂ) * s) atTop (𝓝 (B - (d₀ - N * d₁))) := by
  refine (hg.sub (ho.sub (hc.const_mul N))).congr' (Eventually.of_forall fun r => ?_)
  dsimp only
  ring

/-- Subtract the discrete terms of both truncated periods to compare the
remaining cell integrals on the ordinary group and its cover. -/
theorem kpRankTwoRegularCellBalance : KPRankTwoRegularCellBalanceStatement := by
  intro K _ _ _ n _ hζ C G₀ H Δ Y₀ ν₀ Z X Y _ _ _ _ _ _ _ P hK hρ hmax μN m y _ _ ν hν hfin
    α _ β hβ R _ p₀ p₁ Γ hr d cov c₁ c₀ P₀ U₀
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  have : μN.IsHaarMeasure := (kpTraceLinearUnitary.haar (K := K) (r := 1)).1
  have : μN.IsMulRightInvariant := (kpTraceLinearUnitary.haar (K := K) (r := 1)).2
  have : T2Space (↥H) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
  have : DiscreteTopology Δ := kpTraceNormOneRational_discrete K 2
  have hcompat : IsCompatible Δ μN Measure.count ν₀ := ordinaryPeriodMeasure_compatible (F := K) (r := 1)
  have : T1Space (↥H) := T2Space.t1Space
  let := leftQuotient_t2Space Δ Subgroup.isClosed_of_discreteTopology
  have : IsFiniteMeasure ν₀ := finite_ordinaryPeriodMeasure K
  let D := splitQuotientCutoff K hK hρ y
  have hd : ∀ r, IsCompact (D r) := isCompact_splitQuotientCutoff K hK hρ y
  have hm : ∀ r, MeasurableSet (D r) := fun r => (hd r).measurableSet
  have ho := cutoff_compl_tendsto ν₀ hm (eventually_mem_splitQuotientCutoff K hK hρ y)
  have hcover := kpCoverWordCell K n hζ C ν hν α β hβ R p₁ D hm hd ho
  refine ⟨hcover.1, ?_⟩
  intro V hv τ Fv f u hmatch t b k hk hc hg he hb g hgb B₀ I
  obtain ⟨B₁,hB₁,hcell⟩ := hcover.2 V hv u (fun v a x => by
    simpa only [Units.val_inv_eq_inv_val] using (hmatch v).1 a x) b k hk hc hg he
  refine ⟨B₁,hB₁,?_⟩
  intro htc₀ htc₁ W G S tG tg t₂ ms bs sc horb μw hμw ϖ j U hU T L J f₀ l w k' f' u' a A M
    T₀ Q₀ T₁ L₀ L₁ d₀ d₁
  obtain ⟨F,U',B,hF,hU',hbal,hB,hlim⟩ := kpRankTwoRegularWordPeriodSingleAverage K n hζ C
    P hK hρ hmax μN m y hcompat α V hv f u hmatch b k hk hc hg he hb g hgb μw 1 l
  simp only [mul_one] at hB hlim
  refine ⟨F,U',B,hF,hU',hbal,hB,?_⟩
  have h₀ := kpOrdinaryWordCell K α p₀ D hm hd ho V g f htc₀ 1 l
  have h₁ := hcell htc₁ μw U hU T w
  simp only [mul_one, one_mul, hgb] at h₀
  rw [hU'] at hlim
  exact subtract_cell_limits (L₀ := L₀) (L₁ := L₁) (M := M) hlim h₀ h₁

end Langlands.KazhdanPatterson
