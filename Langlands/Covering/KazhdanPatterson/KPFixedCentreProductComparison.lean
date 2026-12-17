import Langlands.Covering.KazhdanPatterson.KPFixedCentreCoverWord
import Langlands.Covering.KazhdanPatterson.KPTraceEllipticSupport
import Langlands.Covering.KazhdanPatterson.KPFixedCentreStarFactors

/-! # Operator comparison for full test products -/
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
local notation "Γ" => kpSplitCentreRationalSubgroup C.datum C.rationalLift
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

open Langlands.JacquetLanglands Langlands.GroupScheme
open private outside_finset from Langlands.Covering.KazhdanPatterson.KPFixedCentreTestProduct
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "R" => kpTraceNormOneEmbedding K (r+1)
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "π" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)

/-- A nonzero value of the full test projects to a place where the local
factor is nonzero, with the same underlying finite-place matrix. -/
theorem IsCoverProduct.support {s : M → ℂ} {F : ∀ i, (C.datum.localCocycle i).Extension → ℂ}
    (hs : IsCoverProduct C.datum s F) (v : Global.FinitePlace K) (x : M) (hx : s x ≠ 0) :
    ∃ y, F (.inl v) y ≠ 0 ∧ y.right = kpTracePlaceProjection v (r+1) (π x) := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift C.datum) x
  obtain ⟨g,rfl⟩ := C.datum.coverMap_surjective a
  obtain ⟨S,hS,ht,hv⟩ := (hs.and ((outside_finset g.eventually).and
    (eventually_ge_atTop ({Sum.inl v} : Finset P)))).exists
  rw [hS g ht] at hx
  refine ⟨g (.inl v), (Finset.prod_ne_zero_iff.mp hx) _ (hv (Finset.mem_singleton_self _)), ?_⟩
  change _ = kpAdelicGLEval (r+1) (.inl v) (π (q (C.datum.coverMap g))).val
  rw [kpSplitCentreQuotientProjection_eval_finite]
  rfl

/-- Local regular elliptic support of the covered factor passes to any
compact representative supported in the full product. -/
theorem IsCoverProduct.ellipticAt {s b : M → ℂ} {F : ∀ i, (C.datum.localCocycle i).Extension → ℂ}
    (hs : IsCoverProduct C.datum s F) (hb : Function.support b ⊆ Function.support s)
    {v : Global.FinitePlace K} (hel : ∀ y, F (.inl v) y ≠ 0 → IsRegularElliptic y.right) :
    kpTraceEllipticAt v π b := by
  intro x hx
  obtain ⟨y,hy,he⟩ := hs.support C v x (hb hx)
  rw [← he]
  exact hel y hy

/-- Matching with regular elliptic support on both sides at a common
distinguished place. -/
def HasEllipticMatchingFactors (Y : Finset (Global.FinitePlace K))
    (f : ∀ w : P, (L) w → ℂ) (F : ∀ i, (C.datum.localCocycle i).Extension → ℂ)
    (kind : InfiniteMatchKind := .pointwise) : Prop :=
  C.HasMatchingFactors Y f F kind ∧ ∃ v ∈ Y, IsEllipticSupported (f (.inl v)) ∧
    ∀ y, F (.inl v) y ≠ 0 → IsRegularElliptic y.right

variable {Y V : Finset (Global.FinitePlace K)}
  {f : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ}
  {F : ∀ w, (C.datum.localCocycle w).Extension → ℂ}

local notation "W" => {w // w ∉ V}
local notation "i" => (⟨fun w : W => Sum.inl w.val, Sum.inl_injective.comp Subtype.val_injective⟩ : W ↪ P)
local notation "J" => Fin (r+2) × Bool

/-- The distinguished elliptic place is unchanged by outside insertion. -/
theorem HasEllipticMatchingFactors.word {kind : InfiniteMatchKind}
    (hm : C.HasEllipticMatchingFactors Y f F kind) (hY : Y ⊆ V)
    (h : ∀ w : W, C.IsTameUnitPair w.val (f (i w)) (F (i w)))
    {U : ∀ w : W, List J → ((C.datum.localCocycle (.inl w.val)).Extension → ℂ) →
      (C.datum.localCocycle (.inl w.val)).Extension → ℂ}
    (hU : ∀ w : W, C.IsTameWordOperator w.val (U w))
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1) (l : List (W × J)) :
    C.HasEllipticMatchingFactors Y (kpTraceLinearInsert l f) (C.coverWordInsert U l F) kind := by
  obtain ⟨hm,v,hv,hel,hec⟩ := hm
  refine ⟨hm.word C hY h hU ho hr l, v, hv, ?_⟩
  let S := (l.map Prod.fst).toFinset
  have hs : ∀ z ∈ l, z.1 ∈ S := fun z hz => List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have ha : Sum.inl v ∉ S.map i := by
    intro hmem
    obtain ⟨a,_,h₁⟩ := Finset.mem_map.mp hmem
    exact a.property ((Sum.inl.inj h₁).symm ▸ hY hv)
  rw [linearInsert_eq_replaceFactors l S hs]
  unfold coverWordInsert
  erw [kpReplaceFactors.away i S _ _ ha, kpReplaceFactors.away i S _ _ ha]
  exact ⟨hel,hec⟩

variable [T2Space (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [LocallyCompactSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [SecondCountableTopology (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [DiscreteTopology (kpSplitCentreRationalSubgroup C.datum C.rationalLift)]
  [T2Space (AdelicGL.determinantNormOne K (r+1))]
  [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
  [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
  [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
  [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
  [DiscreteTopology (adelicDeterminantNormOneRational K (r+1))]
  {dg : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  {dx : Measure (AdelicGL.determinantNormOne K (r+1))} [dx.IsHaarMeasure] [dx.IsMulRightInvariant]

/-- Equal traces for matched full products with regular elliptic support at
one distinguished place and compatible Haar measures on the two groups. -/
theorem HasEllipticMatchingFactors.compare {kind : InfiniteMatchKind}
    (hm : C.HasEllipticMatchingFactors Y f F kind)
    (hf : ∀ w, Continuous (f w)) (hF : ∀ w, Continuous (F w))
    (hμ : dg.map π = dx) {s : KPTraceCentralTest Δ} {t : KPTraceCentralTest Γ} {z b : ℂ}
    (hs : IsLinearProduct s.full f) (ht : IsCoverProduct C.datum t.full F)
    (ha : kpTraceAntiGenuine ((q).comp (inl C.datum.cocycle)) C.ε t.f)
    (hss : Function.support s.f ⊆ Function.support s.full)
    (hst : Function.support t.f ⊆ Function.support t.full)
    (hz : kpTraceOperatorTrace Δ dx s.cut z) (hb : kpTraceOperatorTrace Γ dg t.cut b) : b = z := by
  obtain ⟨hm,v,hv,hel,hec⟩ := hm
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj (Nat.succ_ne_zero r)
  have hA (a : rootsOfUnity n K) : a ^ n = 1 := Subtype.ext a.property
  have hl : kpTraceEllipticAt v (MonoidHom.id N) s.f := fun g hg =>
    hel _ (hs.support (.inl v) g (hss hg))
  have hc := ht.ellipticAt C hst hec
  have hz' : kpTraceCentralTrace Δ R dx s z :=
    ⟨(hl.cut (Nat.succ_ne_zero r) Function.surjective_id).rational R (fun _ => rfl),hz⟩
  have hb' : kpTraceCentralTrace Γ ((q).comp σ) dg t b :=
    ⟨(hc.cut (Nat.succ_ne_zero r) hq.surjective).rational _
      (kpSplitCentreQuotientProjection_rational D σ hσ (Nat.succ_ne_zero r)),hb⟩
  refine C.compare_of_test_products_of_orbital_matching (Nat.succ_pos r) hm.1 hv
    (MatchesAtInfinity.orbital C hm.2) hf hF hμ s t ?_ ?_ ha hs ht
  · refine hz'.expansion kpTraceNormOneEmbedding_injective kpTraceNormOneEmbedding_range
      (N).subtype continuous_subtype_val (fun _ => rfl) ?_
    intro x hx
    exact ⟨adelicRegularCentralizerCompactQuotient K (r+1) x hx.2 hx.1,
      isClosed_normOneRationalConjugacyOrbit K (r+1) (Nat.succ_ne_zero r) x hx.1 (R x) rfl⟩
  · exact hb'.expansion (kpTraceSplitEmbedding_injective D σ hσ (Nat.succ_ne_zero r))
      (kpTraceSplitEmbedding_range D σ) ((N).subtype.comp π)
      (continuous_subtype_val.comp hq.continuous)
      (kpSplitCentreQuotientProjection_rational D σ hσ (Nat.succ_ne_zero r))
      (kpSplitCentreRational_compact_closed D σ hσ C.levels C.proj (Nat.succ_ne_zero r) hA)

variable [CompactSpace (AdeleQuotient K)]
  {t : KPTraceCentralTest (kpSplitCentreRationalSubgroup C.datum C.rationalLift)}
  [t.μ.IsHaarMeasure] {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
  {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
local notation "Z" => Subgroup.center C.datum.cocycle.Extension
local notation "H" => Lp ℂ 2 ν

set_option maxHeartbeats 5000000 in
/-- With pushforward Haar normalization the outside word sums have scalar one.
The linear moments and a single covered trace-class operator suffice. -/
theorem HasEllipticMatchingFactors.outsideWordTraces {kind : InfiniteMatchKind}
    (hm : C.HasEllipticMatchingFactors Y f F kind)
    (hY : Y ⊆ V) (h : ∀ w : W, C.IsTameUnitPair w.val (f (i w)) (F (i w)))
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1) (hμ : dg.map π = dx)
    {B : ∀ w : P, Subgroup ((L) w)} {ω : ∀ w : P, Subgroup.center ((L) w) →* ℂˣ}
    (hf : IsKPRestrictedTest B ω f)
    {a : kpTraceLinearIndex r V → ℂ} (hl : HasKPLinearWordTraces dx f a)
    (hne : ν ≠ 0) (hΩ : Continuous Ω)
    (ht : ∀ z : Z, z.val ∈ kpAutomorphicSubgroup C.datum C.rationalLift → Ω z = 1)
    (he : ∀ x, Ω ⟨inl C.datum.cocycle x, C.datum.cocycle.inl_mem_center x⟩ = C.ε.val x)
    (hw : ∀ (z : Z) (y : Subgroup.center M), q z.val = y.val → t.ω y = Ω z)
    (hF : IsKPRestrictedTest C.datum.liftedLevel (kpTraceCoverRestriction C.datum Ω) F)
    (hp : HasKPTestProduct ((q).comp C.datum.coverMap) t.full F)
    {A : H →L[ℂ] H} (hA : t.RealizesCut dg (kpSplitCentreQuotientAction D ν hν) A)
    (hc : IsTraceClass A) : C.HasOutsideWordTraces hν t dg F a 1 := by
  intro U hU l
  obtain ⟨s,z,hs,hss,hz,hsum⟩ := hl l
  obtain ⟨u,b,hu,ha,hsu,hb,htb⟩ := C.exists_coverWordTest hν hne hΩ ht he hw hF hp hA hc hU l
  have hfl := restricted_linearInsert hf l
  have hFu := C.restricted_coverWordInsert hU l hF
  have hml := hm.word C hY h hU ho hr l
  have heq : b = z := hml.compare C (fun w => (hfl.full w).1) (fun w => (hFu.full w).1)
    hμ hs hu ha hss hsu hz hb
  let S := (l.map Prod.fst).toFinset
  refine ⟨S,C.coverWordInsert U l F,b,?_,?_,?_,htb,?_⟩
  · exact fun z hz => List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩)
  · exact fun w hw => kpReplaceFactors.away i S F _ hw
  · exact fun w hw => kpReplaceFactors.at_place i S F _ hw
  · rw [one_mul,heq]
    exact hsum

end Langlands.KazhdanPatterson.KPTraceCoverData
