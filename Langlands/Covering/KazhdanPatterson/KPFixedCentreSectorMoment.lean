import Langlands.Covering.KazhdanPatterson.KPFixedCentreSectorWeights
import Langlands.Covering.KazhdanPatterson.KPDiscreteTestProduct

/-! # Finite spherical moments on the fixed central sector -/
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
private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.Hecke.HeckeAlgebra
open Langlands.TraceFormula.RestrictedTensor
open scoped Classical
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun i => NormalizedTwoCocycle.Extension (D.localCocycle i)
local notation "p" => (q).comp D.coverMap

private abbrev sectorPlaceEq (K : Type) [Field K] [NumberField K] :
    DecidableEq (KTheory.NumberFieldPlace K) := inferInstance

private theorem sector_separate {X : Submodule ℂ H}
    (hx : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) [CompleteSpace X]
    {i : V} {U : Type} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ (L i) U}
    (hi : IsKPL2RightTranslationIsotypic ν hν ρ (D.localEmbedding i) X) (d : DecidableEq V) :
    letI := d
    OccurrencesSeparate (kpSummandQuotientAction D ν hν X hx)
      ((p).comp (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i)) ρ := by
  have heq : d = sectorPlaceEq K := Subsingleton.elim _ _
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

/-- A local replacement and its multiplier on a summand. The original factor
is left invariant, and the new factor is a corner convolution. The multiplier
is computed on a local model with at most one fixed line. -/
def IsKPSphericalReplacement (hν : IsKPQuotientRightInvariant D σ ν) (X : Submodule ℂ H)
    (i : V) (b b' : L i → ℂ) (c : ℂ) : Prop :=
  ∃ (_ : T2Space (L i)) (_ : LocallyCompactSpace (L i)) (_ : SecondCountableTopology (L i))
    (_ : TotallyDisconnectedSpace (L i)) (_ : MeasurableSpace (L i)) (_ : BorelSpace (L i))
    (μ : Measure (L i)) (_ : μ.IsHaarMeasure) (J : OpenSubgroup (L i))
    (hJ : IsCompact (J : Set (L i))) (a : Corner μ J hJ)
    (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (ρ : Representation ℂ (L i) U)
    (hρ : IsAdmissible ρ), IsKPL2RightTranslationIsotypic ν hν ρ (D.localEmbedding i) X ∧
    Module.finrank ℂ (fixedVectors ρ J.toSubgroup) ≤ 1 ∧
    (∀ k : J, ∀ x, b ((k : L i) * x) = b x) ∧ b' = kpCornerConvolution μ J hJ a b ∧
    c = Character.distribution μ ρ hρ (Character.cornerTestFunction μ J hJ a)

variable [IsFiniteMeasure ν] [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf
    (Subgroup.center (D.cocycle.Extension ⧸ kpSplitCentreLift D)))]
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  {w : C → ℂ} {F' : ∀ i, (D.localCocycle i).Extension → ℂ}

include hr hOpen hπ hA hσ


theorem IsKPSphericalReplacement.change {X : Submodule ℂ H}
    (hx : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) [CompleteSpace X]
    (hz : ∀ z : Subgroup.center M, ∀ x, kpSummandQuotientAction D ν hν X hx z.val x =
      (t.ω z : ℂ) • x)
    {i : V} {b b' : L i → ℂ} {c : ℂ} (h : IsKPSphericalReplacement hν X i b b' c) :
    IsKPTraceChange p t (kpSummandQuotientAction D ν hν X hx) dg i b b' c := by
  obtain ⟨_,_,_,_,_,_,μ,_,J,hJ,a,U,_,_,ρ,hρ,his,hd,hb,he,hc⟩ := h
  rw [he,hc]
  have hq : Continuous q := (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous
  refine isKPTraceChange_spherical (G := fun v => L v) (K := D.liftedLevel) (t := t) (dg := dg)
    («p» := p) (R := kpSummandQuotientAction D ν hν X hx) ?_ ?_
    ((QuotientGroup.mk'_surjective _).comp D.coverMap_surjective)
    (hq.comp D.continuous_coverMap) ?_ i μ J hJ hρ
    (sector_separate hx his (fun _ _ => Classical.propDecidable _)) hd a b hb
  · intro x
    apply (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous_iff.mpr
    exact (continuous_kpL2RightAction_orbit hν hσ hOpen hπ hr hA x.val).subtype_mk _
  · intro z hzg x
    rw [hz,t.trivial z hzg,Units.val_one,one_smul]
  · intro g x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) g
    exact (kpL2RightTranslate ν hν g).norm_map x.val

/-- Finite spherical changes multiply each weight by its product of local traces. -/
theorem HasKPSectorWeights.finite (hw : HasKPSectorWeights hν C t dg F w)
    (S : Finset V) (c : C → V → ℂ) (hoff : ∀ i ∉ S, F' i = F i)
    (hon : ∀ j : C, ∀ i ∈ S, IsKPSphericalReplacement hν j.val i (F i) (F' i) (c j i)) :
    HasKPSectorWeights hν C t dg F' (fun j => (∏ i ∈ S, c j i) * w j) := by
  intro j
  obtain ⟨hx,hz,hv⟩ := hw j
  let : CompleteSpace j.val := hx.1.completeSpace_coe
  refine ⟨hx,hz,hv.finite S (c j) hoff ?_⟩
  intro i hi
  exact (hon j i hi).change hr hOpen hπ hA hσ hx hz

/-- A summable trace for the changed factors computes a moment of the original weights. -/
theorem HasKPSectorWeights.moment (hw : HasKPSectorWeights hν C t dg F w)
    (S : Finset V) (c : C → V → ℂ) (hoff : ∀ i ∉ S, F' i = F i)
    (hon : ∀ j : C, ∀ i ∈ S, IsKPSphericalReplacement hν j.val i (F i) (F' i) (c j i))
    {w' : C → ℂ} (hw' : HasKPSectorWeights hν C t dg F' w') {a : ℂ} (ha : HasSum w' a) :
    HasSum (fun j => (∏ i ∈ S, c j i) * w j) a := by
  rw [hw'.unique hr hOpen hπ hA hσ (hw.finite hr hOpen hπ hA hσ S c hoff hon)] at ha
  exact ha

set_option maxHeartbeats 600000 in
/-- A local model with no fixed vectors at a left invariant factor forces the
original weight to vanish, even before any spherical replacements. -/
theorem HasKPSectorWeights.zero_of_no_fixed (hw : HasKPSectorWeights hν C t dg F w)
    (j : C) (i : V) [T2Space (L i)] [LocallyCompactSpace (L i)] [SecondCountableTopology (L i)]
    [TotallyDisconnectedSpace (L i)] [MeasurableSpace (L i)] [BorelSpace (L i)]
    (μ : Measure (L i)) [μ.IsHaarMeasure] (J : OpenSubgroup (L i)) (hJ : IsCompact (J : Set (L i)))
    {U : Type} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ (L i) U} (hρ : IsAdmissible ρ)
    (his : IsKPL2RightTranslationIsotypic ν hν ρ (D.localEmbedding i) j.val)
    (hb : ∀ k : J, ∀ x, F i ((k : L i) * x) = F i x)
    (hd : Module.finrank ℂ (fixedVectors ρ J.toSubgroup) = 0) : w j = 0 := by
  obtain ⟨hx,hz,hv⟩ := hw j
  let : CompleteSpace j.val := hx.1.completeSpace_coe
  have hq : Continuous q := (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous
  refine HasKPTraceValue.zero_of_no_fixed (G := fun v => L v) (K := D.liftedLevel) (t := t)
    (dg := dg) («p» := p) (R := kpSummandQuotientAction D ν hν j.val hx) (f := F) ?_ ?_ ((QuotientGroup.mk'_surjective _).comp D.coverMap_surjective)
    (hq.comp D.continuous_coverMap) ?_ i μ J hJ hρ
    (sector_separate hx his (fun _ _ => Classical.propDecidable _)) hv hb hd
  · intro x
    apply (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous_iff.mpr
    exact (continuous_kpL2RightAction_orbit hν hσ hOpen hπ hr hA x.val).subtype_mk _
  · intro z hzg x
    rw [hz,t.trivial z hzg,Units.val_one,one_smul]
  · intro g x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) g
    exact (kpL2RightTranslate ν hν g).norm_map x.val

end Langlands.KazhdanPatterson
