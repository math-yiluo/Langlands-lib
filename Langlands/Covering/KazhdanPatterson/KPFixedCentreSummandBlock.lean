import Langlands.Covering.KazhdanPatterson.KPFixedCentreSecondBlock
import Langlands.Covering.KazhdanPatterson.KPSummandProductTraceProof

/-! # The trace of the product integral on a discrete summand -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Analysis _root_.Topology
open Langlands.TraceFormula.IsotypicTrace
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.InnerProductSpace Classical
attribute [local instance] trivialCoefficientAction
open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis Langlands.TraceFormula.RestrictedTensor
open Langlands.Analysis.OperatorIdeals

/-- The operator acting by the given vector integrals is trace class of trace `a`. -/
def HasKPBlockTrace {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : E → E) (a : ℂ) : Prop :=
  ∃ T : E →L[ℂ] E, (∀ x, T x = F x) ∧ IsTraceClass (E := E) T ∧ operatorTrace (E := E) T = a

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 7000000 in
/-- A trace-class archimedean action gives the trace of the integrated tensor
in product coordinates for a summand spherical outside the selected places. -/
theorem kpSummandBlockTrace :
  ∀ (K : Type) [Field K] [NumberField K] (n r : ℕ) [NeZero n] (A : Type) [CommGroup A]
    [Finite A] (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r) A)
    (σ : RationalGL K r →* D.cocycle.Extension)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension],
    r ≠ 0 → (∀ a : A, a ^ n = 1) →
    (∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ) →
    (∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)) →
    (∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) →
    ∀ (ν : Measure (KPAutomorphicQuotient D σ)) (hν : IsKPQuotientRightInvariant D σ ν)
      [IsFiniteMeasure ν] (X : Submodule ℂ (Lp ℂ 2 ν))
      (hX : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X),
    let R := restrictAction (kpL2RightOperator ν hν) X hX.2.2.1
    let H := R.comp (kpPureArchimedeanSubgroup D).subtype
    letI : CompleteSpace X := hX.1.completeSpace_coe
    ∀ (W : Submodule ℂ X) (hW : IsIrreducibleInvariantSubspace H W),
    letI : CompleteSpace W := hW.2.1.completeSpace_coe
    (∃ T : Finset (KTheory.NumberFieldPlace K), ∀ b ∈ D.levelFamiliesAway T,
        ∀ x ∈ W, R (D.coverMap b) x = x) →
    ∀ (m : ℕ) (v : Fin m ↪ KTheory.NumberFieldPlace K),
    (∀ p, v p ∉ kpArchimedeanPlaces K) →
    (∀ i ∉ Set.range v, i ∉ kpArchimedeanPlaces K →
      IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension) ∧
      IsCompact (D.liftedLevel i : Set (D.localCocycle i).Extension) ∧
      ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
        (τ : Representation ℂ (D.localCocycle i).Extension U),
        IsAdmissible τ ∧ τ.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν τ (D.localEmbedding i) X ∧
        fixedVectors τ (D.liftedLevel i) ≠ ⊥ ∧ Module.finrank ℂ (fixedVectors τ (D.liftedLevel i)) ≤ 1) →
    ∀ (G : Fin m → Type) [∀ p, Group (G p)] [∀ p, TopologicalSpace (G p)]
      [∀ p, IsTopologicalGroup (G p)] [∀ p, T2Space (G p)] [∀ p, LocallyCompactSpace (G p)]
      [∀ p, TotallyDisconnectedSpace (G p)] [∀ p, SecondCountableTopology (G p)]
      [∀ p, MeasurableSpace (G p)] [∀ p, BorelSpace (G p)]
      (μ : ∀ p, Measure (G p)) [∀ p, (μ p).IsHaarMeasure]
      (e : ∀ p, G p ≃ₜ* (D.localCocycle (v p)).Extension),
    ∀ (U : Fin m → Type) [∀ p, AddCommGroup (U p)] [∀ p, Module ℂ (U p)]
      (ρ : ∀ p, Representation ℂ (G p) (U p)) (ha : ∀ p, IsAdmissible (ρ p)),
    (∀ p, (ρ p).IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν (ρ p)
      ((D.localEmbedding (v p)).comp (e p).toMulEquiv.toMonoidHom) X) →
    let S := kpArchimedeanPlaces K
    let B := (∀ i : S, (D.localCocycle i.val).Extension)
    let Z := KPBlockTail D.liftedLevel v S
    ∀ [Fintype S] [∀ i, SecondCountableTopology (D.localCocycle i).Extension]
      [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Z] [BorelSpace Z]
      [SecondCountableTopology Z] [CompactSpace Z]
      (α : Measure B) [SigmaFinite α] (δ : Measure Z) [δ.IsHaarMeasure] [IsProbabilityMeasure δ]
      (χ : A →* ℂˣ) (F : ∀ i, (D.localCocycle i).Extension → ℂ),
    D.IsGenuineLocalFactors χ F →
    (∀ i ∉ Set.range v ∪ S, ∀ g ∈ D.liftedLevel i, F i g = 1) →
    ∀ (f : ∀ p, SchwartzBruhat (G p)), (∀ p g, F (v p) (e p g) = f p g) →
    ∀ (b : B → ℂ), Integrable b α → (∀ y, b y = ∏ i : S, F i.val (y i)) →
    ∀ (Y : W →L[ℂ] W), IsTraceClass (E := W) Y →
    (∀ w : W, (Y w : X) = ∫ y, b y • R (D.kpSecondBlock S y) w ∂α) →
    HasKPBlockTrace (fun x : X => ∫ z, D.restrictedTensor F (D.kpTestBlock S e z) •
      R (D.kpTestBlock S e z) x ∂(Measure.pi μ).prod (α.prod δ))
      ((∏ p, Character.distribution (μ p) (ρ p) (ha p) (f p)) * operatorTrace (E := W) Y) := by
  intro K _ _ n r _ A _ _ D σ _ _ hr hA hσ hOpen hπ ν hν _ X hX R H W hW hlevel
    m v hv hout G _ _ _ _ _ _ _ _ _ μ _ e U _ _ ρ ha hρ S B Z _ _ _ _ _ _ _ _ α _ δ _ _
    χ F hF ht f hf b hb he Y hY hy
  let := D.adelicTopology
  let : CompleteSpace X := hX.1.completeSpace_coe
  let : CompleteSpace W := hW.2.1.completeSpace_coe
  have hnR : ∀ g x, ‖R g x‖ = ‖x‖ := fun g x => (kpL2RightTranslate ν hν g).norm_map x.val
  have hcR : ∀ x, Continuous (fun g => R g x) := fun x =>
    (continuous_kpL2RightAction_orbit hν hσ hOpen hπ hr hA x.val).subtype_mk _
  have ho : ∀ i ∉ Set.range v ∪ S, IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension) :=
    fun i hi => (hout i (fun h => hi (.inl h)) (fun h => hi (.inr h))).1
  have hcB := (D.kpTestBlock_maps e hv ho).1
  obtain ⟨L,hL,hcL,hLY⟩ := D.exists_kpSecondBlock_operator S R hnR α
    (fun x => ((hcR x).comp (D.continuous_kpSecondBlock S)).aestronglyMeasurable) b hb W Y hy
  obtain ⟨hn,hc,hsep,hcomm,_,_,hp⟩ := kpSummandProductTraceData K n r A D σ hr hA hσ hOpen hπ ν hν
    X hX W hW hlevel (Fin m) v hv hout G μ (fun p => (e p).toMulEquiv)
    (fun p => (e p).continuous) U ρ ha hρ
  have hL' : ∀ x, L x = ∫ y, b y • R (D.kpTestBlock S e (1,y,1)) x ∂α := by
    intro x
    rw [hL]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp only; rw [D.kpTestBlock_second S hv e y]
  have hz := hp L Y hcL hLY hY f
  refine ⟨_,?_,hz⟩
  intro x
  exact (D.kpTestBlock_action hv e R hnR μ α δ (fun i => (ha i).1) hn hc hsep hcomm
    (fun y => (hcR y).comp hcB) hF ht f hf b hb he L hL' x).symm

theorem HasKPBlockTrace.smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {F : E → E} {a : ℂ} (h : HasKPBlockTrace F a) (c : ℂ) :
    HasKPBlockTrace (fun x => c • F x) (c * a) := by
  obtain ⟨T,hT,ht,rfl⟩ := h
  refine ⟨c • T,fun x => congrArg (c • ·) (hT x),?_,operatorTrace_smul c T ht⟩
  have he : (1 : E →L[ℂ] E) ∘L T = T := by ext; rfl
  simpa only [ContinuousLinearMap.smul_comp, he] using
    (operatorTrace_comp_comm (c • (1 : E →L[ℂ] E)) T ht).1

end Langlands.KazhdanPatterson
