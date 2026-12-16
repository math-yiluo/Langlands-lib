import Langlands.Covering.KazhdanPatterson.KPFixedCentreProductTraceClass
import Langlands.Covering.KazhdanPatterson.KPFixedCentreCoverProduct

/-! # Covered word traces with support-controlled representatives -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Filter Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open Langlands.BaseChange Langlands.TraceFormula Langlands.Analysis Langlands.Analysis.OperatorIdeals
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)

local notation "M" => C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift C.datum)
local notation "J" => List (Fin (r+2) × Bool)

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

local notation "P" => KTheory.NumberFieldPlace K
local notation "Z" => Subgroup.center C.datum.cocycle.Extension
local notation "Γ" => kpSplitCentreRationalSubgroup C.datum C.rationalLift
local notation "p" => (q).comp C.datum.coverMap
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

variable [T2Space (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [LocallyCompactSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [SecondCountableTopology (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [DiscreteTopology (kpSplitCentreRationalSubgroup C.datum C.rationalLift)]
  {t : KPTraceCentralTest (kpSplitCentreRationalSubgroup C.datum C.rationalLift)}
  {dg : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [t.μ.IsHaarMeasure]
  {F : ∀ i, (C.datum.localCocycle i).Extension → ℂ}
  {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
  {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
  {V : Finset (Global.FinitePlace K)}
local notation "W" => {v // v ∉ V}
local notation "H" => Lp ℂ 2 ν
local notation "π" => kpSplitCentreQuotientAction C.datum ν hν
local notation "i" => (⟨fun w : W => Sum.inl w.val, Sum.inl_injective.comp Subtype.val_injective⟩ : W ↪ P)

/-- The same trace for a support-controlled anti-genuine test on the rational
quotient and the full factors on the automorphic space. -/
def HasCoverTestTrace (t : KPTraceCentralTest Γ) (dg : Measure M) [dg.IsHaarMeasure]
    [dg.IsMulRightInvariant] (F : ∀ w, (C.datum.localCocycle w).Extension → ℂ) : Prop :=
  ∃ (s : KPTraceCentralTest Γ) (z : ℂ), IsCoverProduct C.datum s.full F ∧
    kpTraceAntiGenuine ((q).comp (inl C.datum.cocycle)) C.ε s.f ∧
    Function.support s.f ⊆ Function.support s.full ∧
    kpTraceOperatorTrace Γ dg s.cut z ∧ HasKPSectorTrace hν t dg F z

/-- A full product with a trace-class cut can be tested on an anti-genuine
compact representative supported inside its full average. The same trace
is realized on the given automorphic space. -/
theorem exists_sectorTest (hne : ν ≠ 0) (hΩ : Continuous Ω)
    (ht : ∀ z : Z, z.val ∈ kpAutomorphicSubgroup C.datum C.rationalLift → Ω z = 1)
    (he : ∀ a, Ω ⟨inl C.datum.cocycle a, C.datum.cocycle.inl_mem_center a⟩ = C.ε.val a)
    (hw : ∀ (z : Z) (y : Subgroup.center M), q z.val = y.val → t.ω y = Ω z)
    (hF : IsKPRestrictedTest C.datum.liftedLevel (kpTraceCoverRestriction C.datum Ω) F)
    (hc : HasKPProductOperatorTrace p t dg F) :
    C.HasCoverTestTrace hν t dg F := by
  obtain ⟨u,z,huω,hum,hup,hu⟩ := hc
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a => Subtype.ext a.property
  obtain ⟨s,hsm,hsω,ha,hs,hf⟩ := exists_kpTraceCoverProduct C.datum C.rationalLift hσ
    (Nat.succ_ne_zero r) C.levels C.proj hA C.ε Ω ht he ν hν hne hF hΩ t.μ
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  have hsur : Function.Surjective p := (hq.comp (C.datum.coverMap_isOpenQuotientMap C.levels)).surjective
  have heq : u.full = s.full := hup.unique hsur hs
  have hω : t.ω = s.ω := by
    ext y : 1
    obtain ⟨x,hx⟩ := hq.surjective y.val
    have hx' := (kpTraceSplit_center_iff C.datum (Nat.succ_ne_zero r) C.levels C.proj hA x).mp
      (hx.symm ▸ y.property)
    exact (hw ⟨x,hx'⟩ y hx).trans (hsω ⟨x,hx'⟩ y hx).symm
  have : u.μ.IsHaarMeasure := hum ▸ (inferInstance : t.μ.IsHaarMeasure)
  have hcut := hu.of_full_eq (t := s) (huω.symm.trans hω) (hum.symm.trans hsm.symm) heq
  obtain ⟨ρ,hρ,U,hU⟩ := exists_kpSplitCentreQuotient_intertwiner C.datum C.rationalLift C.levels ν hν hne dg
  obtain ⟨T,hT,hclass,htr⟩ := hcut.realizesCut π ρ hρ U hU
  exact ⟨s,z,hs,ha,hf,hcut,s,T,hω,hsm.symm,hs,hT,hclass,htr⟩

/-- One trace-class cut supplies both quotient traces for every covered word. -/
theorem exists_coverWordTest (hne : ν ≠ 0) (hΩ : Continuous Ω)
    (ht : ∀ z : Z, z.val ∈ kpAutomorphicSubgroup C.datum C.rationalLift → Ω z = 1)
    (he : ∀ a, Ω ⟨inl C.datum.cocycle a, C.datum.cocycle.inl_mem_center a⟩ = C.ε.val a)
    (hw : ∀ (z : Z) (y : Subgroup.center M), q z.val = y.val → t.ω y = Ω z)
    (hF : IsKPRestrictedTest C.datum.liftedLevel (kpTraceCoverRestriction C.datum Ω) F)
    (hp : HasKPTestProduct p t.full F) {A : H →L[ℂ] H} (hA : t.RealizesCut dg π A)
    (hc : IsTraceClass A)
    {U : ∀ w : W, J → ((C.datum.localCocycle (.inl w.val)).Extension → ℂ) →
      (C.datum.localCocycle (.inl w.val)).Extension → ℂ}
    (hU : ∀ w : W, C.IsTameWordOperator w.val (U w)) (l : List (W × Fin (r+2) × Bool)) :
    C.HasCoverTestTrace hν t dg (C.coverWordInsert U l F) := by
  have hc' : HasKPProductOperatorTrace p t dg F := ⟨t,_,rfl,rfl,hp,hA.2.2.2 hc⟩
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  have hcont : Continuous p := hq.continuous.comp (C.datum.coverMap_isOpenQuotientMap C.levels).continuous
  refine C.exists_sectorTest hν hne hΩ ht he hw (C.restricted_coverWordInsert hU l hF) ?_
  exact hc'.replaceFactors hcont i (l.map Prod.fst).toFinset _ (fun w _ =>
    IsTameWordOperator.convolution C w.val (hU w) (kpWordAt w l) (F (i w)))

end Langlands.KazhdanPatterson.KPTraceCoverData
