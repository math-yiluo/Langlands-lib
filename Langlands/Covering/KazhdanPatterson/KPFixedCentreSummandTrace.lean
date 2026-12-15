import Langlands.Covering.KazhdanPatterson.KPFixedCentreTensorTrace
import Langlands.Covering.KazhdanPatterson.KPTraceAdelicTensor
import Langlands.Covering.KazhdanPatterson.KPSimpleTraceFormulaStatement

/-! # The trace of a central tensor on a discrete summand -/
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
open scoped NNReal
open KTheory
open kpTraceCentreCoordinates

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  {σ : RationalGL K r →* D.cocycle.Extension}

local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun i => NormalizedTwoCocycle.Extension (D.localCocycle i)
local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)

/-- The bounded action of the split centre quotient on a discrete summand. -/
def kpSummandQuotientAction (ν : Measure (KPAutomorphicQuotient D σ))
    (hν : IsKPQuotientRightInvariant D σ ν) (X : Submodule ℂ (Lp ℂ 2 ν))
    (hX : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) : M →* (X →L[ℂ] X) :=
  QuotientGroup.lift (kpSplitCentreLift D) (restrictAction (kpL2RightOperator ν hν) X hX.2.2.1)
    (fun g hg => by
      ext1 x
      exact Subtype.ext (LinearMap.congr_fun
        (kpL2RightAction_eq_one_of_mem_splitCentreLift D ν hν hg) x.val))

variable [Finite A] [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 9000000 in
/-- Fixing the selected places, local coordinates and measures gives one nonzero
trace scale for all summands with the prescribed central character and spherical
tail, and for all compatible restricted tensors supported in this block. -/
theorem exists_kpSummandTensorTraceScale
    (hOpen : ∀ᶠ i in cofinite, IsOpen (D.liftedLevel i : Set (L i)))
    (hπ : ∀ i, IsLocalHomeomorph (projection (D.localCocycle i)))
    (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    [∀ i : V, T2Space (GeneralLinear r (KTheory.placeCompletion K i))]
    [∀ i : V, LocallyCompactSpace (GeneralLinear r (KTheory.placeCompletion K i))]
    [∀ i, T2Space (L i)] [∀ i, SecondCountableTopology (L i)] [∀ i, LocallyCompactSpace (L i)]
    [∀ i, MeasurableSpace (Subgroup.center (L i))] [∀ i, BorelSpace (Subgroup.center (L i))]
    [T2Space D.cocycle.Extension] [LocallyCompactSpace D.cocycle.Extension]
    [SecondCountableTopology D.cocycle.Extension]
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    (dg : Measure M) [dg.IsHaarMeasure] {Γ : Subgroup M} (t : KPTraceCentralTest Γ)
    [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center M))]
    (m : ℕ) (v : Fin m ↪ V) (hv : ∀ p, v p ∉ kpArchimedeanPlaces K)
    (ho : ∀ i ∉ Set.range v ∪ kpArchimedeanPlaces K, IsOpen (D.liftedLevel i : Set (L i))) :
    ∀ (G : Fin m → Type) [∀ p, Group (G p)] [∀ p, TopologicalSpace (G p)]
      [∀ p, IsTopologicalGroup (G p)] [∀ p, T2Space (G p)] [∀ p, LocallyCompactSpace (G p)]
      [∀ p, TotallyDisconnectedSpace (G p)] [∀ p, SecondCountableTopology (G p)]
      [∀ p, MeasurableSpace (G p)] [∀ p, BorelSpace (G p)]
      (μ : ∀ p, Measure (G p)) [∀ p, (μ p).IsHaarMeasure]
      (e : ∀ p, G p ≃ₜ* (D.localCocycle (v p)).Extension),
    let S := kpArchimedeanPlaces K
    let B := (∀ i : S, (D.localCocycle i.val).Extension)
    let Z := KPBlockTail D.liftedLevel v S
    ∀ [Fintype S] [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Z] [BorelSpace Z]
      [SecondCountableTopology Z] [CompactSpace Z]
      (α : Measure B) [α.IsHaarMeasure] (δ : Measure Z) [δ.IsHaarMeasure] [IsProbabilityMeasure δ],
    ∃ (mZ : ∀ i, Measure (Subgroup.center (L i))) (c : ℂ),
      (∀ i, (mZ i).IsHaarMeasure) ∧ c ≠ 0 ∧
    ∀ (σ : RationalGL K r →* D.cocycle.Extension),
    (∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ) →
    ∀ (ν : Measure (KPAutomorphicQuotient D σ)) (hν : IsKPQuotientRightInvariant D σ ν)
      [IsFiniteMeasure ν] (X : Submodule ℂ (Lp ℂ 2 ν))
      (hX : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X),
    let R := restrictAction (kpL2RightOperator ν hν) X hX.2.2.1
    let H := R.comp (kpPureArchimedeanSubgroup D).subtype
    letI : CompleteSpace X := hX.1.completeSpace_coe
    let R₀ := kpSummandQuotientAction D ν hν X hX
    (∀ z : Subgroup.center M, ∀ x, R₀ z.val x = (t.ω z : ℂ) • x) →
    ∀ (W : Submodule ℂ X) (hW : IsIrreducibleInvariantSubspace H W),
    letI : CompleteSpace W := hW.2.1.completeSpace_coe
    (∃ T : Finset (KTheory.NumberFieldPlace K), ∀ b ∈ D.levelFamiliesAway T,
        ∀ x ∈ W, R (D.coverMap b) x = x) →
    (∀ i ∉ Set.range v, i ∉ kpArchimedeanPlaces K →
      IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension) ∧
      IsCompact (D.liftedLevel i : Set (D.localCocycle i).Extension) ∧
      ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
        (τ : Representation ℂ (D.localCocycle i).Extension U),
        IsAdmissible τ ∧ τ.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν τ (D.localEmbedding i) X ∧
        fixedVectors τ (D.liftedLevel i) ≠ ⊥ ∧ Module.finrank ℂ (fixedVectors τ (D.liftedLevel i)) ≤ 1) →
    ∀ (U : Fin m → Type) [∀ p, AddCommGroup (U p)] [∀ p, Module ℂ (U p)]
      (ρ : ∀ p, Representation ℂ (G p) (U p)) (ha : ∀ p, IsAdmissible (ρ p)),
    (∀ p, (ρ p).IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν (ρ p)
      ((D.localEmbedding (v p)).comp (e p).toMulEquiv.toMonoidHom) X) →
    ∀ (χ : A →* ℂˣ), (∀ a, χ a * t.ω
      (kpTraceCentreSnd (kpTraceCoverSplit D hOpen hπ hr hA) (D.kpTraceCoefficient a)) = 1) →
    ∀ F : ∀ i, L i → ℂ, (∀ i, Continuous (F i)) → (∀ i, HasCompactSupport (F i)) →
    (∀ i ∉ Set.range v ∪ S, ∀ g, F i g ≠ 0 → g.right ∈ adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r i) →
    D.IsGenuineLocalFactors χ F →
    (∀ i ∉ Set.range v ∪ S, ∀ g ∈ D.liftedLevel i, F i g = 1) →
    ∀ (f : ∀ p, SchwartzBruhat (G p)), (∀ p g, F (v p) (e p g) = f p g) →
    ∀ (b : B → ℂ), Integrable b α → (∀ y, b y = ∏ i : S, F i.val (y i)) →
    ∀ (Y : W →L[ℂ] W), IsTraceClass (E := W) Y →
    (∀ w : W, (Y w : X) = ∫ y, b y • R (D.kpSecondBlock S y) w ∂α) →
    HasKPTraceValue ((q).comp D.coverMap) t R₀ dg
      (fun i => centerAverage (mZ i)
        (restriction D.coverMap D.coverMap_mem_center_iff (kpTraceCoverSplit D hOpen hπ hr hA) t.ω i) (F i))
      (c * ((∏ p, Character.distribution (μ p) (ρ p) (ha p) (f p)) * operatorTrace (E := W) Y)) := by
  intro G _ _ _ _ _ _ _ _ _ μ _ e S B Z _ _ _ _ _ _ _ α _ δ _ _
  let := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace D.cocycle.Extension := borel _
  let : BorelSpace D.cocycle.Extension := ⟨rfl⟩
  let : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  obtain ⟨hb,hm⟩ := D.kpTestBlock_maps e hv ho
  obtain ⟨mZ,c,hmZ,hc,h⟩ := D.exists_kpTensorTraceScale hOpen
    (kpTraceCoverSplit D hOpen hπ hr hA) Measure.haar dg (D.kpTestBlock S e)
    ((Measure.pi μ).prod (α.prod δ)) t hπ (kpTrace_compact_open_levels (K := K) n r)
    hb hm (D.kpTestBlock_finite_ker e hv)
  refine ⟨mZ,c,hmZ,hc,?_⟩
  intro σ hσ ν hν _ X hX R H R₀ hω W hW hlevel hout U _ _ ρ ha hρ χ hχ F hf hk hs hF ht f he b hb' he' Y hY hy
  let : CompleteSpace X := hX.1.completeSpace_coe
  let : CompleteSpace W := hW.2.1.completeSpace_coe
  have hR (x : X) : Continuous (fun g => R₀ g x) := by
    apply (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous_iff.mpr
    exact (continuous_kpL2RightAction_orbit hν hσ hOpen hπ hr hA x.val).subtype_mk _
  have hT : (Set.range v ∪ S).Nonempty := (Set.range_nonempty Sum.inr).mono Set.subset_union_right
  have htail := ((Set.finite_range v).union (Set.toFinite S)).compl_mem_cofinite
  have htr := h R₀ hR hω χ hχ F hF hf hk (Eventually.mono htail hs)
    (by rw [D.kpTestBlock_range]; exact D.restrictedTensor_zero_off_kpBlockCover hv hF hT hs)
  have heq : (MonoidHom.snd ℝ≥0ˣ M).comp ((kpTraceCoverSplit D hOpen hπ hr hA)).toMonoidHom = q := by
    ext1 x
    exact congrArg Prod.snd (kpTraceCoverSplit_apply D hOpen hπ hr hA x)
  rw [heq] at htr
  apply htr
  simp only [kpTraceCoverSplit_apply]
  exact kpSummandBlockTrace K n r A D σ hr hA hσ hOpen hπ ν hν X hX W hW hlevel m v hv hout
    G μ e U ρ ha hρ α δ χ F hF ht f he b hb' he' Y hY hy

end Langlands.KazhdanPatterson
