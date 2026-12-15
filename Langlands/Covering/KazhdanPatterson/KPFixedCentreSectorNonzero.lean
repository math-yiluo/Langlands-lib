import Langlands.Covering.KazhdanPatterson.KPFixedCentreLevelRecovery
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSectorWeights
import Langlands.Covering.KazhdanPatterson.KPDiscreteTestProduct

/-! # Detecting nonzero local characters in the fixed central sector -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter Langlands.Global Langlands.Analysis Langlands.Analysis.OperatorIdeals
open NormalizedTwoCocycle.Extension (inl projection)
attribute [local instance] trivialCoefficientAction

open scoped RestrictedProduct
section Bounded
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H] [TopologicalSpace H]
  {p : (Πʳ i, [G i, K i]) →* H} [IsTopologicalGroup H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} {t : KPTraceCentralTest Γ} {f : ∀ i, G i → ℂ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A full product with prescribed central character and measure. -/
def HasKPFullProduct (p : (Πʳ i, [G i, K i]) →* H) (t : KPTraceCentralTest Γ)
    (f : ∀ i, G i → ℂ) : Prop :=
  ∃ s : KPTraceCentralTest Γ, t.ω = s.ω ∧ t.μ = s.μ ∧ HasKPTestProduct p s.full f

theorem HasKPFullProduct.bounded (h : HasKPFullProduct p t f)
    (R : H →* (E →L[ℂ] E)) (hn : ∀ g y, ‖R g y‖ = ‖y‖) (hc : ∀ y, Continuous fun g => R g y)
    (dg : Measure H) [dg.IsHaarMeasure] : HasKPBoundedProduct p t R dg f := by
  obtain ⟨s,hω,hm,hs⟩ := h
  let := s.finite
  obtain ⟨hcont, hcomp⟩ := kpTraceCutoffAverage_compact (Γ.subgroupOf (Subgroup.center H))
    (Subgroup.center H).subtype s.ω s.μ continuous_subtype_val s.continuous_char s.cutoff s.continuous s.compact
  have hi : Integrable s.cut dg := hcont.integrable_of_hasCompactSupport hcomp
  exact ⟨s,integratedIsometricAction dg R hn (fun y => (hc y).aestronglyMeasurable) s.cut hi,
    hω,hm,hs,fun _ => rfl⟩

end Bounded

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  {σ : RationalGL K r →* D.cocycle.Extension}
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}

local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "H" => Lp ℂ 2 ν
private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.Hecke.HeckeAlgebra
open Langlands.TraceFormula.RestrictedTensor
open scoped Classical
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun i => NormalizedTwoCocycle.Extension (D.localCocycle i)
local notation "p" => (q).comp D.coverMap
private abbrev fullProductPlaceEq (K : Type) [Field K] [NumberField K] :
    DecidableEq (KTheory.NumberFieldPlace K) := inferInstance

private theorem fullProduct_separate {X : Submodule ℂ H}
    (hx : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) [CompleteSpace X]
    {i : V} {U : Type} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ (L i) U}
    (hi : IsKPL2RightTranslationIsotypic ν hν ρ (D.localEmbedding i) X) (d : DecidableEq V) :
    letI := d
    OccurrencesSeparate (kpSummandQuotientAction D ν hν X hx)
      ((p).comp (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i)) ρ := by
  have heq : d = fullProductPlaceEq K := Subsingleton.elim _ _
  subst d
  intro B B' he
  apply hi.occurrencesSeparate hν hx.2.2.1 B B'
  exact fun J hj => he J (fun g x => hj g x)


variable {C : Set (Submodule ℂ (Lp ℂ 2 ν))}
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

variable [IsFiniteMeasure ν] [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf
    (Subgroup.center (D.cocycle.Extension ⧸ kpSplitCentreLift D)))]
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  {w : C → ℂ} {F' : ∀ i, (D.localCocycle i).Extension → ℂ}

include hr hOpen hπ hA hσ

set_option maxHeartbeats 2000000 in
/-- A nonzero summand weight forces a nonzero local trace at a corner factor
if the underlying level occurs in a full product. -/
theorem HasKPSectorWeights.nonzero (hw : HasKPSectorWeights hν C t dg F w)
    (j : C) (hj : w j ≠ 0) (i : V) [T2Space (L i)] [LocallyCompactSpace (L i)]
    [SecondCountableTopology (L i)] [TotallyDisconnectedSpace (L i)] [MeasurableSpace (L i)]
    [BorelSpace (L i)] (μ : Measure (L i)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (α : Measure (Subgroup.center (L i))) [IsFiniteMeasureOnCompacts α]
    (ω : Subgroup.center (L i) →* ℂˣ) (hω : Continuous ω)
    (J : OpenSubgroup (L i)) (hJ : IsCompact (J : Set (L i))) (a : Corner μ J hJ)
    {U : Type} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ (L i) U} (hρ : IsAdmissible ρ)
    (hi : ρ.IsIrreducible) (his : IsKPL2RightTranslationIsotypic ν hν ρ (D.localEmbedding i) j.val)
    (hoff : ∀ k, k ≠ i → F k = F' k) (h0 : F' i = kpFullLevel μ α ω J hJ)
    (h1 : F i = centerAverage α ω (Character.cornerTestFunction μ J hJ a))
    (hb : HasKPFullProduct p t F') :
    Character.distribution μ ρ hρ (Character.cornerTestFunction μ J hJ a) ≠ 0 := by
  obtain ⟨hx,hz,hv⟩ := hw j
  let : CompleteSpace j.val := hx.1.completeSpace_coe
  have hq : Continuous q := (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous
  let R := kpSummandQuotientAction D ν hν j.val hx
  have hn : ∀ g x, ‖R g x‖ = ‖x‖ := by
    intro g x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) g
    exact (kpL2RightTranslate ν hν g).norm_map x.val
  have hc : ∀ x, Continuous fun g => R g x := by
    intro x
    apply (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous_iff.mpr
    exact (continuous_kpL2RightAction_orbit hν hσ hOpen hπ hr hA x.val).subtype_mk _
  refine HasKPTraceValue.distribution_ne_zero (G := fun v => L v) (K := D.liftedLevel) (t := t)
    («p» := p) (hq.comp D.continuous_coverMap) i μ α ω hω J hJ R hn hc ?_ dg
    ((QuotientGroup.mk'_surjective _).comp D.coverMap_surjective) hρ hi ?_ a hoff h0 h1
    (hb.bounded R hn hc dg) hv hj
  · intro z hzg x
    unfold R
    rw [hz,t.trivial z hzg,Units.val_one,one_smul]
  · exact fullProduct_separate hx his (fun _ _ => Classical.propDecidable _)

end Langlands.KazhdanPatterson
