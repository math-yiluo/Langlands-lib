import Langlands.Covering.KazhdanPatterson.KPFixedCentreWordMoment

/-! # Word moments from trace-class central products -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter Langlands.Global Langlands.Analysis Langlands.Analysis.OperatorIdeals
open NormalizedTwoCocycle.Extension (inl projection)
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  {σ : RationalGL K r →* D.cocycle.Extension}
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}

local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "H" => Lp ℂ 2 ν
local notation "π" => kpSplitCentreQuotientAction D ν hν

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

variable {Ω : Subgroup.center D.cocycle.Extension →* ℂˣ} {ε : A →* ℂˣ}
  {C : Set (Submodule ℂ (Lp ℂ 2 ν))}
  [Finite A] [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]
  (hr : r ≠ 0) (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) (hA : ∀ a : A, a ^ n = 1)

variable [IsTopologicalGroup (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [T2Space (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [LocallyCompactSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [SecondCountableTopology (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [MeasurableSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [BorelSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  {Γ : Subgroup (D.cocycle.Extension ⧸ kpSplitCentreLift D)}
  {t : KPTraceCentralTest Γ} {dg : Measure (D.cocycle.Extension ⧸ kpSplitCentreLift D)}
  {F : ∀ i, (D.localCocycle i).Extension → ℂ}

/-- An ambient trace of the given factors, using the reference central
character and central measure. The representative and cutoff may vary. -/
def HasKPSectorTrace [DiscreteTopology Γ] (hν : IsKPQuotientRightInvariant D σ ν) (t : KPTraceCentralTest Γ)
    (dg : Measure M) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] (F : ∀ i, (D.localCocycle i).Extension → ℂ) (a : ℂ) : Prop :=
  ∃ (s : KPTraceCentralTest Γ) (T : H →L[ℂ] H), t.ω = s.ω ∧ t.μ = s.μ ∧
    HasKPTestProduct ((q).comp D.coverMap) s.full F ∧ s.RealizesCut dg (kpSplitCentreQuotientAction D ν hν) T ∧
    IsTraceClass T ∧ operatorTrace T = a

omit [Finite A] [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]
  [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [BorelSpace M] in
/-- The choice of reference representative and cutoff does not affect
which weights realize the factors. -/
theorem HasKPSectorWeights.reference {s : KPTraceCentralTest Γ} {w : C → ℂ}
    (hs : HasKPSectorWeights hν C s dg F w) (hω : t.ω = s.ω) (hμ : t.μ = s.μ) :
    HasKPSectorWeights hν C t dg F w := by
  intro i
  obtain ⟨hx,hz,u,T,hω',hμ',hu⟩ := hs i
  refine ⟨hx,?_,u,T,hω.trans hω',hμ.trans hμ',hu⟩
  intro z x
  rw [hω]
  exact hz z x

variable [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [DiscreteTopology Γ]
  (hC : IsKPSectorExpansion hν ε Ω C)
  (hε : ∀ a, Ω ⟨inl D.cocycle a, D.cocycle.inl_mem_center a⟩ = ε a)
  (hw : ∀ (z : Subgroup.center D.cocycle.Extension)
    (y : Subgroup.center (D.cocycle.Extension ⧸ kpSplitCentreLift D)),
    QuotientGroup.mk' (kpSplitCentreLift D) z.val = y.val → t.ω y = Ω z)

include hr hOpen hπ hA hC hε hw

/-- Each trace has an expansion with the same reference normalization. -/
theorem HasKPSectorTrace.weights {a : ℂ} (h : HasKPSectorTrace hν t dg F a) :
    ∃ w : C → ℂ, HasKPSectorWeights hν C t dg F w ∧ HasSum w a := by
  obtain ⟨s,T,hω,hμ,hp,hs,ht,rfl⟩ := h
  obtain ⟨hb,ha⟩ := hs.sectorWeights hr hOpen hπ hA hC hε
    (fun z y he => (congrFun (congrArg DFunLike.coe hω.symm) y).trans (hw z y he)) ht hp
  exact ⟨_,hb.reference hω hμ,ha⟩

variable [IsFiniteMeasure ν] [t.μ.IsHaarMeasure]
  [DiscreteTopology (Γ.subgroupOf (Subgroup.center (D.cocycle.Extension ⧸ kpSplitCentreLift D)))]
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

include hσ in
/-- For any changed trace-class product, the original diagonal coefficients
sum against the word to the changed operator trace. -/
theorem KPTraceCentralTest.RealizesCut.wordMoment
    {T : H →L[ℂ] H} (hT : t.RealizesCut dg π T) (ht : IsTraceClass T)
    (hp : HasKPTestProduct ((q).comp D.coverMap) t.full F)
    {W I : Type} [DecidableEq W] (e : W ↪ KTheory.NumberFieldPlace K)
    (s : C → W → I → ℂ) (l : List (W × I × Bool))
    (S : Finset W) (hS : ∀ t ∈ l, t.1 ∈ S)
    {F' : ∀ i, (D.localCocycle i).Extension → ℂ} (hoff : ∀ i ∉ S.map e, F' i = F i)
    (hon : ∀ j : C, ∀ v ∈ S, IsKPSupportedReplacement hν j.val (e v) (F (e v)) (F' (e v))
      (kpCornerWord (s j v) (kpWordAt v l))) {a : ℂ} (h : HasKPSectorTrace hν t dg F' a) :
    HasSum (fun j : C => kpDiscreteTraceWeight C T j.val * (l.map (kpWordLetter (s j))).prod) a := by
  obtain ⟨hb,_⟩ := hT.sectorWeights hr hOpen hπ hA hC hε hw ht hp
  obtain ⟨w',hb',ha⟩ := h.weights hr hOpen hπ hA hC hε hw
  exact hb.wordMoment hr hOpen hπ hA hσ e s l S hS hoff hon hb' ha

end Langlands.KazhdanPatterson
