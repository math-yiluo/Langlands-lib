import Langlands.Covering.KazhdanPatterson.KPTraceCompressionScale
import Langlands.Covering.KazhdanPatterson.KPTraceTensorConvolution

/-! # The finite character factors of a covering tensor compression -/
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

/-- The archimedean integral on the specified invariant subspace has a
trace-class representative of trace `a`. -/
def HasKPArchBlockTrace {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (R : D.cocycle.Extension →* (X →L[ℂ] X)) (W : Submodule ℂ X) [CompleteSpace W]
    (S : Set (KTheory.NumberFieldPlace K)) [Fintype S]
    [MeasurableSpace (∀ i : S, L i.val)] (α : Measure (∀ i : S, L i.val))
    (F : ∀ i, L i → ℂ) (a : ℂ) : Prop :=
  let b := fun y : (∀ i : S, L i.val) => ∏ i : S, F i.val (y i)
  Integrable b α ∧ ∃ Y : W →L[ℂ] W, IsTraceClass (E := W) Y ∧
    (∀ w : W, (Y w : X) = ∫ y, b y • R (D.kpSecondBlock S y) w ∂α) ∧ operatorTrace (E := W) Y = a

variable [Finite A] [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 9000000 in
/-- One scale works simultaneously for all supported tensors and all
irreducible summands with the required fixed lines and central action. -/
theorem exists_kpSummandCompressionScale
    (hOpen : ∀ᶠ i in cofinite, IsOpen (D.liftedLevel i : Set (L i)))
    (hπ : ∀ i, IsLocalHomeomorph (projection (D.localCocycle i)))
    (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    [∀ i, T2Space (L i)] [∀ i, SecondCountableTopology (L i)] [∀ i, LocallyCompactSpace (L i)]
    [T2Space D.cocycle.Extension] [LocallyCompactSpace D.cocycle.Extension]
    [SecondCountableTopology D.cocycle.Extension]
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    (dg : Measure M) [dg.IsHaarMeasure] {Γ : Subgroup M} (t : KPTraceCentralTest Γ)
    [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center M))]
    (m₀ : Measure ℝ≥0ˣ) [m₀.IsHaarMeasure] (c : ℂ) (hc : c ≠ 0)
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
    ∃ d : ℂ, d ≠ 0 ∧
    ∀ s : KPTraceCentralTest Γ, t.μ = s.μ →
    ∀ (σ : RationalGL K r →* D.cocycle.Extension),
    (∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ) →
    ∀ (ν : Measure (KPAutomorphicQuotient D σ)) (hν : IsKPQuotientRightInvariant D σ ν)
      [IsFiniteMeasure ν] (X : Submodule ℂ (Lp ℂ 2 ν))
      (hX : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X),
    let R := restrictAction (kpL2RightOperator ν hν) X hX.2.2.1
    let H := R.comp (kpPureArchimedeanSubgroup D).subtype
    letI : CompleteSpace X := hX.1.completeSpace_coe
    let R₀ := kpSummandQuotientAction D ν hν X hX
    (∀ z : Subgroup.center M, ∀ x, R₀ z.val x = (s.ω z : ℂ) • x) →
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
    ∀ {ε : A →* ℂˣ} {f₀ : ∀ i : V, GeneralLinear r (KTheory.placeCompletion K i) → ℂ}
      {F : ∀ i, L i → ℂ}, kpTraceTensorFactors D ε f₀ F →
    (∀ i ∉ Set.range v ∪ S, ∀ g, F i g ≠ 0 → g.right ∈ adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r i) →
    (∀ i ∉ Set.range v ∪ S, ∀ g ∈ D.liftedLevel i, F i g = 1) →
    ∀ (f : ∀ p, SchwartzBruhat (G p)), (∀ p g, F (v p) (e p g) = f p g) →
    ∀ a : ℂ, HasKPArchBlockTrace D R W S α F a →
    s.f = kpTraceNormalizedSplit (kpTraceCoverSplit D hOpen hπ hr hA) m₀ c (D.restrictedTensor F) →
    ∀ (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν), IsKPCutIntegral s dg (kpSplitCentreQuotientAction D ν hν) T →
    ∀ (B₀ : Set (Submodule ℂ (Lp ℂ 2 ν))), X ∈ B₀ →
    kpDiscreteTraceWeight B₀ T X = d * ((∏ p, Character.distribution (μ p) (ρ p) (ha p) (f p)) * a) := by
  intro G _ _ _ _ _ _ _ _ _ μ _ e S B Z _ _ _ _ _ _ _ α _ δ _ _
  let := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace D.cocycle.Extension := borel _
  let : BorelSpace D.cocycle.Extension := ⟨rfl⟩
  let : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  obtain ⟨hb,hm⟩ := D.kpTestBlock_maps e hv ho
  obtain ⟨d,hd,h⟩ := exists_kpCompressionScale (kpTraceCoverSplit D hOpen hπ hr hA) m₀ dg
    (D.kpTestBlock S e) ((Measure.pi μ).prod (α.prod δ)) t hb hm (D.kpTestBlock_finite_ker e hv) c hc
  refine ⟨d,hd,?_⟩
  intro s hμ σ hσ ν hν _ X hX R H R₀ hω W hW hlevel hout U _ _ ρ ha hρ ε f₀ F hF hs ht f he a hi htst T hcut B₀ hx
  let : CompleteSpace X := hX.1.completeSpace_coe
  let : CompleteSpace W := hW.2.1.completeSpace_coe
  have hR (x : X) : Continuous (fun g => R₀ g x) := by
    apply (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous_iff.mpr
    exact (continuous_kpL2RightAction_orbit hν hσ hOpen hπ hr hA x.val).subtype_mk _
  have hT : (Set.range v ∪ S).Nonempty := (Set.range_nonempty Sum.inr).mono Set.subset_union_right
  have hk := hF.restrictedCover D hOpen hπ
  refine IsKPCompressionScale.weight _ _ _ _ _ _ h hμ hcut hx R₀ (kpSummandQuotientAction_val hX)
    hR hω hk.cont hk.compact ?_ htst ?_
  · rw [D.kpTestBlock_range]
    exact D.restrictedTensor_zero_off_kpBlockCover hv hF.2.2.2.1 hT hs
  obtain ⟨hint,Y,hY,hy,rfl⟩ := hi
  simp only [kpTraceCoverSplit_apply]
  exact kpSummandBlockTrace K n r A D σ hr hA hσ hOpen hπ ν hν X hX W hW hlevel m v hv hout
    G μ e U ρ ha hρ α δ ε⁻¹ F hF.2.2.2.1 ht f he _ hint (fun _ => rfl) Y hY hy

end Langlands.KazhdanPatterson
