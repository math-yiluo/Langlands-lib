import Langlands.Covering.KazhdanPatterson.KPCoverWordCellStatement
import Langlands.Covering.KazhdanPatterson.KPLabelConvolutionWordProof

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open Langlands.Archimedean Langlands.UnitaryOccurrence KPArchRadial KPTraceCoverData
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical Manifold ContDiff
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open _root_.MeasureTheory.Measure Langlands.QuotientIntegration Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.GeneralLinearGroupPoints JacquetLanglands BaseChange RankTwoMoments
open Langlands.Analysis.OperatorIdeals Filter
open scoped _root_.Topology NNReal
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology

open scoped CompactlySupported
attribute [local irreducible] IsTraceClass operatorTrace

namespace KPTraceCoverData
open private quotient_norm quotient_continuous from Langlands.Covering.KazhdanPatterson.KPJointCoverOperator
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)

local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D C.levels C.proj
local notation "hr" => (by decide : (2 : ℕ) ≠ 0)
local notation "d" => kpTraceCoverSplit D C.levels C.proj hr (fun b => Subtype.ext b.property)
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space E := (cov).t2Space
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj hr
  (fun b => Subtype.ext b.property)
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2

variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ) [IsFiniteMeasure δ]
    [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (μ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)) [μ.IsHaarMeasure]
local notation "H" => Lp ℂ 2 δ
local notation "R" => kpSplitCentreQuotientAction D δ hδ
open Langlands.GroupScheme _root_.AlgebraicGeometry
private local instance : LocallyOfFiniteType (kpLinearScheme K 2).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin 2)).smooth
  inferInstance
private local instance : MeasurableSpace E := borel _
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : LocallyCompactSpace E := (cov).locallyCompactSpace
private local instance : SecondCountableTopology E := (cov).secondCountableTopology
private local instance : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov

private theorem normalized_action {k : E → ℂ} (hk : Continuous k) (hK : HasCompactSupport k) :
    let c := (haarScalarFactor ((α.prod μ).map (d).symm) (coverHaarMeasure cov) : ℝ)
    ∃ J : H →L[ℂ] H,
      (∀ x, J x = c • ((n : ℂ)⁻¹ • kpTraceCoverIntegral D C.levels C.proj C.rationalLift hδ k x)) ∧
      ∀ x, J x = ∫ g, kpTraceNormalizedSplit d α n k g • R g x ∂μ := by
  intro c
  refine ⟨kpTraceSplitOperator d α n μ R (quotient_norm C hδ) (quotient_continuous C hδ) hk hK,
    fun x => ?_, fun x => rfl⟩
  refine (kpTraceSplitOperator.full d α n μ R (quotient_norm C hδ) (quotient_continuous C hδ)
    (coverHaarMeasure cov) hk hK x).trans ?_
  simp only [kpTraceCoverSplit_apply]
  rfl
end KPTraceCoverData

/-- The discrete trace of an inserted covering convolution from its period
and the cell integral on the orthogonal complement. -/
theorem kpCoverWordCell : KPCoverWordCellStatement := by
  intro K _ _ n _ hζ C Γ Y Z cov M hr d G₀ N Δ _ _ _ _ _ _ ν hν hfin α _ β δ hβ A _ p D hm hb ho c
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  let : MeasurableSpace Z := borel _
  have : BorelSpace Z := ⟨rfl⟩
  have : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K 2).X.hom := by
    have := (isConnectedReductive_generalLinear K (Fin 2)).smooth
    infer_instance
  have : LocallyCompactSpace Z := cov.locallyCompactSpace
  have : T2Space Z := cov.t2Space
  have : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov
  have : T2Space M := kpSplitCentreQuotient_t2Space C.datum C.levels C.proj hr (fun b => Subtype.ext b.property)
  have : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc C.datum C.levels C.proj).1
  have : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc C.datum C.levels C.proj).2
  have : β.IsHaarMeasure := hβ.1
  have := d.symm.isHaarMeasure_map (α.prod β)
  constructor
  · have hc := haarScalarFactor_pos_of_isHaarMeasure ((α.prod β).map d.symm) (coverHaarMeasure cov)
    unfold c
    exact_mod_cast hc
  intro V hv τ u hu t b k hk hK hg he I
  obtain ⟨J,hJ,_⟩ := C.normalized_action hν α β hk hK
  refine ⟨J,hJ,?_⟩
  intro htc W G S _ _ m _ U hU F j L l k' hc T
  let : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
  have : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
  have : ∀ w, SecondCountableTopology (G w) := fun w => localSplit_secondCountableTopology _ (S w)
  let B := kpDiscreteWordOperator (m := 1) (G := G) hν m j hc U hU F l
  obtain ⟨hk',hK',_,_,hw⟩ := kpLabelConvolutionWord K n hζ C V hv u hu b k hk hK hg he m U hU F l
  obtain ⟨J',hJ',hint⟩ := C.normalized_action hν α β hk' hK'
  have heq : T = J' := by
    ext1 x
    change B (J x) = J' x
    rw [hJ, hJ', B.map_smul_of_tower, map_smul]
    exact congrArg (fun y => c • ((n : ℂ)⁻¹ • y)) (hw ν hν x)
  have hs := kpTraceNormalizedSplit_test d α (n : ℂ) hk' hK'
  let f : C_c(M, ℂ) := ⟨⟨kpTraceNormalizedSplit d α n k', hs.1⟩, hs.2⟩
  have htr : IsTraceClass (C.jointCoverDiscrete hν T) := C.jointCoverDiscrete_traceClass hν htc B
  rw [heq] at htr ⊢
  exact A.cellRemainder_tendsto p hβ hm hb ho f hint htr

end Langlands.KazhdanPatterson
