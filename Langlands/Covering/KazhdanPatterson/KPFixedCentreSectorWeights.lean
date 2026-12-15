import Langlands.Covering.KazhdanPatterson.KPFixedCentreSectorSum
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSummandWeight
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTraceFactor
import Langlands.Covering.KazhdanPatterson.KPTraceDiscreteRange
import Langlands.Covering.KazhdanPatterson.KPTraceSplitRational

/-! # Traces of local products on a common family of central summands -/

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

include hr hOpen hπ hA in
/-- The full central action upstairs determines the central action on the quotient summand. -/
theorem HasKPCentralAction.quotient {X : Submodule ℂ H}
    (hX : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X)
    (hx : HasKPCentralAction ν hν Ω X) {ω : Subgroup.center M →* ℂˣ}
    (hw : ∀ (z : Subgroup.center D.cocycle.Extension) (y : Subgroup.center M),
      q z.val = y.val → ω y = Ω z) (y : Subgroup.center M) (x : X) :
    kpSummandQuotientAction D ν hν X hX y.val x = (ω y : ℂ) • x := by
  obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) y.val
  have hc := (kpTraceSplit_center_iff D hr hOpen hπ hA z).mp (hz.symm ▸ y.property)
  rw [hw ⟨z,hc⟩ y hz, ← hz]
  exact Subtype.ext (hx ⟨z,hc⟩ x x.property)

variable [IsTopologicalGroup (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [T2Space (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [LocallyCompactSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [SecondCountableTopology (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [MeasurableSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [BorelSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  {Γ : Subgroup (D.cocycle.Extension ⧸ kpSplitCentreLift D)}
  {t : KPTraceCentralTest Γ} {dg : Measure (D.cocycle.Extension ⧸ kpSplitCentreLift D)}
  {F : ∀ i, (D.localCocycle i).Extension → ℂ}

/-- Each coefficient is a trace value on its own discrete summand with the
central character and central measure of the reference test. -/
def HasKPSectorWeights (hν : IsKPQuotientRightInvariant D σ ν) (C : Set (Submodule ℂ H))
    (t : KPTraceCentralTest Γ) (dg : Measure M) (F : ∀ i, (D.localCocycle i).Extension → ℂ)
    (w : C → ℂ) : Prop :=
  ∀ i : C, ∃ hX : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) i.val,
    letI : CompleteSpace i.val := hX.1.completeSpace_coe
    let R := kpSummandQuotientAction D ν hν i.val hX
    (∀ z : Subgroup.center M, ∀ x, R z.val x = (t.ω z : ℂ) • x) ∧
    HasKPTraceValue ((q).comp D.coverMap) t R dg F (w i)

variable [dg.IsHaarMeasure] [dg.IsMulRightInvariant]

include hr hOpen hπ hA in
/-- A trace-class cutoff product admits a summable family of coefficients on
the chosen sector. Each coefficient is itself a trace of the same factors. -/
theorem KPTraceCentralTest.RealizesCut.sectorWeights [DiscreteTopology Γ]
    (hC : IsKPSectorExpansion hν ε Ω C)
    (hε : ∀ a, Ω ⟨inl D.cocycle a, D.cocycle.inl_mem_center a⟩ = ε a)
    (hw : ∀ (z : Subgroup.center D.cocycle.Extension) (y : Subgroup.center M),
      q z.val = y.val → t.ω y = Ω z)
    {T : H →L[ℂ] H} (hT : t.RealizesCut dg π T) (ht : IsTraceClass T)
    (hp : HasKPTestProduct ((q).comp D.coverMap) t.full F) :
    HasKPSectorWeights hν C t dg F (fun i => kpDiscreteTraceWeight C T i.val) ∧
    HasSum (fun i : C => kpDiscreteTraceWeight C T i.val) (operatorTrace T) := by
  have hz (x : H) : T x ∈ kpCentralEigenspace hν Ω := by
    intro z
    have hc := (kpTraceSplit_center_iff D hr hOpen hπ hA _).mpr z.property
    rw [← hw z ⟨_,hc⟩ rfl]
    exact hT.2.1 ⟨_,hc⟩ x
  have hg (x : H) : T x ∈ kpGenuineL2 ν hν ε := by
    intro a
    rw [← hε]
    exact hz x ⟨_,D.cocycle.inl_mem_center a⟩
  refine ⟨?_, hC.2.2 T ht (kpSplitCentreQuotientAction.discrete_range hT.1 ht) hg hz⟩
  intro i
  obtain ⟨hx,hω⟩ := hC.1 _ i.property
  exact ⟨hx.2,hω.quotient hr hOpen hπ hA hx.2 hw,hT.summandWeight ht hp i.property hx.2⟩

include hr hOpen hπ hA in
/-- Two realizations with the same factors and normalization have equal
weights at every index, including distinct copies of the same representation. -/
theorem HasKPSectorWeights.unique [IsFiniteMeasure ν] [t.μ.IsHaarMeasure]
    [DiscreteTopology (Γ.subgroupOf (Subgroup.center M))]
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    {w w' : C → ℂ} (hw : HasKPSectorWeights hν C t dg F w)
    (hw' : HasKPSectorWeights hν C t dg F w') : w = w' := by
  funext i
  obtain ⟨hx,hz,hv⟩ := hw i
  obtain ⟨_,_,hv'⟩ := hw' i
  let : CompleteSpace i.val := hx.1.completeSpace_coe
  apply hv.unique _ _ ((QuotientGroup.mk'_surjective _).comp D.coverMap_surjective) hv'
  · intro x
    apply (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous_iff.mpr
    exact (continuous_kpL2RightAction_orbit hν hσ hOpen hπ hr hA x.val).subtype_mk _
  · intro z hzg x
    rw [hz, t.trivial z hzg, Units.val_one, one_smul]

end Langlands.KazhdanPatterson
