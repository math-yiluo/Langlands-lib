import Langlands.Covering.KazhdanPatterson.KPFixedCentrePositiveLinear
import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedDistribution

/-! # Positive weights on the corrected covering spectrum -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
variable {G P M D : Type}
  [Group G] [TopologicalSpace G]
  [Group P] [TopologicalSpace P] [MeasurableSpace P]
  [Group M] [TopologicalSpace M] [MeasurableSpace M]
  [Group D] [MeasurableSpace D]
  (e : G ≃ₜ* P × M) (α : Measure P) (μ : Measure M) (β : D →* G) (δ : Measure D)
  {Γ : Subgroup M} (t : KPTraceCentralTest Γ)

section Existence
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup P] [LocallyCompactSpace P] [SecondCountableTopology P] [BorelSpace P]
  [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [BorelSpace M]
  [TopologicalSpace D] [IsTopologicalGroup D] [BorelSpace D]
  [α.IsHaarMeasure] [μ.IsHaarMeasure] [δ.IsHaarMeasure]
  [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center M))]

/-- The positive scale is independent of the summand and the test, including the
choice of a cutoff for the central lattice. -/
theorem exists_positiveKPCompressionScale (hb : Continuous β) (ho : IsOpenMap β)
    (hf : (β.ker : Set D).Finite) (c : ℂ) (hc : IsKPPositiveWeight c) :
    ∃ d : ℂ, IsKPPositiveWeight d ∧ IsKPCompressionScale e α μ β δ t c d := by
  obtain ⟨η,hη,hmap⟩ := exists_kpOpenRangeHaar β δ hb ho hf
  let d := kpSplitActionScale e α μ t η c
  refine ⟨d,kpSplitActionScale_positive e α μ t η hc,?_⟩
  intro s hm H _ _ _ π T hT X hX R hr hR hω k hk hK hz hs a ha
  obtain ⟨U,hU,hu,htr⟩ := ha.smul d
  have he : orthogonalCompression X T = U := by
    ext1 x
    have hz' (z : Subgroup.center M) (g : M) : R (z.val * g) x = (s.ω z : ℂ) • R g x := by
      rw [map_mul]
      exact hω z _
    rw [kpCut_orthogonalCompression hT hr, hU, s.integral_normalizedSplit e α μ β δ η hb hmap c
      hk hK hz hs (fun g => R g x) (hR x) hz', ← kpSplitActionScale_congr e α μ t η c s hm]
  rw [he]
  exact ⟨hu,htr⟩

end Existence
end Langlands.KazhdanPatterson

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

variable [Finite A] [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 9000000 in
/-- One positive scale works simultaneously for all supported tensors and all
irreducible summands with the required fixed lines and central action. -/
theorem exists_positiveKPSummandCompressionScale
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
    (m₀ : Measure ℝ≥0ˣ) [m₀.IsHaarMeasure] (c : ℂ) (hc : IsKPPositiveWeight c)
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
    ∃ d : ℂ, IsKPPositiveWeight d ∧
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
  obtain ⟨d,hd,h⟩ := exists_positiveKPCompressionScale (kpTraceCoverSplit D hOpen hπ hr hA) m₀ dg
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

set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.IsotypicTrace Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis
open Langlands.TraceFormula.RestrictedTensor kpTraceCentreCoordinates
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction
attribute [local instance] TraceChart.grp TraceChart.top TraceChart.tg TraceChart.t2 TraceChart.lc
  TraceChart.td TraceChart.sc TraceChart.ms TraceChart.bor TraceChart.haar

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

local notation "D" => C.datum
local notation "Y" => KTheory.NumberFieldPlace K
local notation "B" => fun i => NormalizedTwoCocycle.Extension ((D).localCocycle i)
local notation "L" => fun i => GeneralLinear (r+1) (KTheory.placeCompletion K i)
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (r+1)
local notation "S" => kpArchimedeanPlaces K
local notation "P" => ∀ i : ↥(kpArchimedeanPlaces K), (B) i.val
local notation "σ" => C.rationalLift
local notation "Q" => KPAutomorphicQuotient D σ
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance splitBorel : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

variable {l : ℕ} (v : Fin l ↪ KTheory.NumberFieldPlace K)

set_option backward.isDefEq.respectTransparency false in
/-- The same positive compression scalar works for all tensors with a fixed finite
block and a fixed rational central cutoff. -/
theorem exists_positiveBlockScale (hv : ∀ i, v i ∉ S)
    (d : ∀ i, C.TraceChart (v i)) [Fintype ↥(kpArchimedeanPlaces K)] [MeasurableSpace (P)]
    (α : Measure (P)) [MeasurableSpace M] (dg : Measure M) (ρ : Measure (Subgroup.center M))
    (m₀ : Measure ℝ≥0ˣ) [m₀.IsHaarMeasure] (t : ℂ) (ht : IsKPPositiveWeight t) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ [BorelSpace (P)] [α.IsHaarMeasure] [BorelSpace M] [dg.IsHaarMeasure] [ρ.IsHaarMeasure],
    (∀ i ∉ Set.range v ∪ S, IsCompact ((D).liftedLevel i : Set ((B) i)) ∧
      IsOpen ((D).liftedLevel i : Set ((B) i))) →
    ∀ (Ω : Z →* ℂˣ) (ψ : Subgroup.center M →* ℂˣ), kpTraceRationalCharacter Γ ψ →
    (∀ (z : Z) (y : Subgroup.center M), q z.val = y.val → ψ y = Ω z) →
    ∀ (z : Subgroup.center M → ℂ), kpTraceCutoff ((Γ).subgroupOf (Subgroup.center M)) z →
    ∃ b : ℂ, IsKPPositiveWeight b ∧
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant D σ ν) [IsFiniteMeasure ν]
      {A : Set (Submodule ℂ (Lp ℂ 2 ν))} {X : Submodule ℂ (Lp ℂ 2 ν)}, X ∈ A →
    ∀ (hX : IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X), HasKPCentralAction ν hν Ω X →
    (∀ i ∉ Set.range v, i ∉ S → C.OutsideLine i hν X) →
    ∀ {f : ∀ i, (L) i → ℂ} {F : ∀ i, (B) i → ℂ}, kpTraceTensorFactors D C.ε.val f F →
    (∀ i ∉ Set.range v ∪ S, ∀ g, F i g ≠ 0 → g.right ∈ (J) i) →
    (∀ i ∉ Set.range v ∪ S, ∀ g ∈ (D).liftedLevel i, F i g = 1) →
    ∀ {a u : ℂ}, C.DistributionBlock v d hν X F a → C.ArchBlockValue α hν hX F u →
    let U := kpTraceAdelicCoverTest D C.levels C.proj (Nat.succ_ne_zero r)
      (fun x => Subtype.ext x.property) m₀ t F
    ∀ (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν), kpTraceTensorOperator D σ hν Ω C.ε.val dg U
      (kpTraceCutoffAverage (Subgroup.center M).subtype ψ ρ z U) T →
    kpDiscreteTraceWeight A T X = b * (a * u) := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
  let := Langlands.TraceFormula.discreteTopology_subgroupOf Γ (Subgroup.center M)
  intro _ _ _ _ _ ho Ω ψ hψ hω z hz
  obtain ⟨_,_,_,ht₂,hsc,hlc,_,_,_,_,htE,hlE,hsE,htM,hlM,hsM⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let I := ↥((Set.range v ∪ S)ᶜ : Set Y)
  let Z₀ := KPBlockTail (D).liftedLevel v S
  have := finitePlace_countable K
  have : Countable Y := inferInstanceAs (Countable (Global.FinitePlace K ⊕ NumberField.InfinitePlace K))
  have : Countable I := inferInstanceAs (Countable ↥((Set.range v ∪ S)ᶜ : Set Y))
  have : ∀ i : I, SecondCountableTopology ((D).liftedLevel i.val) := fun i => by
    let := hsc i.val
    exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : ∀ i : I, CompactSpace ((D).liftedLevel i.val) := fun i =>
    isCompact_iff_compactSpace.mp (ho i.val i.property).1
  let : MeasurableSpace Z₀ := borel _
  have : BorelSpace Z₀ := ⟨rfl⟩
  let e (i) : (d i).G ≃ₜ* (B) (v i) := ⟨(d i).e,(d i).he.continuous,
    (d i).e.toEquiv.continuous_symm_iff.mpr (d i).he.isOpenMap⟩
  let s₀ := hψ.test ρ hz (continuous_zero : Continuous (0 : M → ℂ)) (HasCompactSupport.zero)
  have : s₀.μ.IsHaarMeasure := inferInstanceAs ρ.IsHaarMeasure
  obtain ⟨b,hb,hb'⟩ := exists_positiveKPSummandCompressionScale D C.levels C.proj (Nat.succ_ne_zero r)
    (fun x => Subtype.ext x.property) dg s₀ m₀ t ht l v hv (fun i hi => (ho i hi).2)
    (fun i => (d i).G) (fun i => (d i).μ) e α (compactProbabilityHaar Z₀)
  refine ⟨b,hb,?_⟩
  intro ν hν _ A X hx hX hΩ hout f F hF hs hl a u ha hu U T hT
  obtain ⟨W,hW,hlev,harch⟩ := hu
  obtain ⟨R,g,m,π,hπ,y,hi,hy,hprod⟩ := ha.models C v
  have hk := hF.restrictedCover D C.levels C.proj
  obtain ⟨hc,hc'⟩ := kpTraceNormalizedSplit_test (kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
    (fun x => Subtype.ext x.property)) m₀ t hk.cont hk.compact
  let s := hψ.test ρ hz hc hc'
  have hq := HasKPCentralAction.quotient (Nat.succ_ne_zero r) C.levels C.proj
    (fun x => Subtype.ext x.property) hX.2 hΩ hω
  rw [← hprod]
  exact hb' s rfl σ hσ ν hν X hX.2 hq W hW hlev hout R π hπ hi hF hs hl y hy u harch rfl T hT.1 A hx

end Langlands.KazhdanPatterson.KPTraceCoverData

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Correspondence Langlands.Unramified Langlands.BaseChange
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical
set_option maxRecDepth 8192

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

open GeneralLinear GeneralLinear.Iwasawa Langlands.Automorphic CompletionPadic
open HarmonicAnalysis HarmonicAnalysis.Distribution
open scoped NNReal

local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "B" => fun i => NormalizedTwoCocycle.Extension (C.datum.localCocycle i)

variable {V : Finset (Global.FinitePlace K)}

local notation "W" => {v // v ∉ V}
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "E₀" => fun w : W => CompletionPadic.padicField w.val
local notation "Z" => Subgroup.center C.datum.cocycle.Extension
local notation "Δ" => ∀ w : W, ((σ₀) w).Extension →* rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "tame" => kpNumberFieldTamePlaces (K := K) n
local notation "place₀" => fun w : W => (Sum.inl w.val : KTheory.NumberFieldPlace K)
local notation "ι" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs
namespace CorrectedPlaces

section Local
variable {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)}
  {hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n}
  {δ : ∀ w : {v // v ∉ V}, (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension →*
    rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion}
  (hδ : C.CorrectedPlaces Ω V T₀ hv δ) (w : {v // v ∉ V})
local notation "σ" => (σ₀) w
local notation "Fv" => (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "j" => (ι) w
local notation "D" => C.tameSplit w.val (hv w)
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ w.val
local notation "a₀" => (hδ.2.2 w).1.equiv
local notation "j₀" => hδ.embedding C w
local notation "i₀" => (place₀) w
local notation "G" => (σ).Extension
local notation "χ" => kpFinitePlaceCoefficientCharacter hζ w.val C.ε.val C.ε.property
local notation "U₀" => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (kpNumberFieldIntegralRings i₀)
local notation "P" => projection (C.datum.localCocycle i₀)

open private model from Langlands.Covering.KazhdanPatterson.KPTraceCorrectedCharacter
open private level scale_pos from Langlands.Covering.KazhdanPatterson.KPTraceLocalDistribution

/-- A place added to the selected block has a single positive distribution value,
uniform in the quotient and in the summand of the corrected spectrum. -/
theorem positiveUnitDistribution [MeasurableSpace (Subgroup.center ((B) i₀))]
    (p : Measure (Subgroup.center ((B) i₀))) :
    letI := C.topology
    letI := C.group
    letI := (D).topology
    letI := (D).isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
    letI := (D).t2Space
    letI := (D).locallyCompactSpace
    letI := (D).totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    letI : BorelSpace G := ⟨rfl⟩
    ∀ [T2Space ((B) i₀)] [BorelSpace (Subgroup.center ((B) i₀))] [p.IsHaarMeasure]
      (μ : Measure G) [μ.IsHaarMeasure], ∃ b : ℂ, IsKPPositiveWeight b ∧
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {A : Set (Submodule ℂ (Lp ℂ 2 ν))} (X : hδ.traceIndex C hν A),
    C.LocalDistribution i₀ μ (hδ.coordinate C w) hν X.val (C.correctedCoverUnit w.val p a₀) b := by
  let := C.topology
  let := C.group
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro _ _ _ μ _
  let := Fintype.ofFinite (rootsOfUnity n Fv)
  let U := kpLiftOpenSubgroup σ D
  have hU := isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
  let b : ℂ := kpTraceUnitScale p ((U₀).comap P)
  have hb : IsKPPositiveWeight b := IsKPPositiveWeight.nnreal (scale_pos C w p)
  have hvol : 0 < μ.real (U : Set G) := ENNReal.toReal_pos
    (U.isOpen.measure_ne_zero μ ⟨1,U.one_mem⟩) hU.measure_ne_top
  have hn : IsKPPositiveWeight (Fintype.card (rootsOfUnity n Fv) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using IsKPPositiveWeight.real
      (show 0 < (Fintype.card (rootsOfUnity n Fv) : ℝ) by exact_mod_cast Fintype.card_pos)
  refine ⟨_,hb.mul (hn.mul (IsKPPositiveWeight.real hvol)),?_⟩
  intro ν hν hfin A X
  obtain ⟨_,hX,x,hx,hne,hfix⟩ := X.property
  obtain ⟨R,_,_,ρ,_,_,_,ha,hi,his,hg,hline⟩ := model C hδ w ν hν hfin X.val hX
  let π : Representation ℂ G R := ρ.comp (a₀).toMonoidHom
  have hd := hline (IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν μ j₀
    (hδ.continuous_orbit C w ν hν hfin) U hU X.val π his ⟨x,hx,hne,hfix w⟩ ha.1)
  have hj : (C.datum.localEmbedding i₀).comp (hδ.coordinate C w).toMonoidHom = j₀ :=
    MonoidHom.ext fun y => (congrFun (hδ.embedding_eq C w) y).symm
  refine ⟨R,inferInstance,inferInstance,π,ha,b • kpTraceLevelIndicator (inl σ) (χ).val U hU,
    hi,by rwa [hj],?_,?_⟩
  · intro y
    rw [hδ.coordinate_apply C w, ← C.localCoverChange_apply, correctedCoverUnit,
      Function.comp_apply, MulEquiv.symm_apply_apply]
    change b * kpTraceTailUnit C.datum C.ε.val i₀ (C.traceLocalEquiv w.val y) =
      b * kpTraceLevelIndicator (inl σ) (χ).val U hU y
    rw [kpTraceLevelIndicator_eq _ _ _ _ (χ).property (level C w)]
    rfl
  · rw [map_smul,smul_eq_mul]
    exact congrArg (b * ·) (kpTraceLevelIndicator_distribution (inl σ) (χ).val U hU μ π ha hg hd)

end Local
end CorrectedPlaces
end Langlands.KazhdanPatterson.KPTraceCoverData

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Correspondence Langlands.Unramified Langlands.BaseChange
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical
set_option maxRecDepth 8192

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

open GeneralLinear GeneralLinear.Iwasawa Langlands.Automorphic CompletionPadic
open HarmonicAnalysis HarmonicAnalysis.Distribution
open scoped NNReal

local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "B" => fun i => NormalizedTwoCocycle.Extension (C.datum.localCocycle i)
local notation "Y" => KTheory.NumberFieldPlace K

attribute [local instance] TraceChart.grp TraceChart.top TraceChart.tg TraceChart.t2 TraceChart.lc
  TraceChart.td TraceChart.sc TraceChart.ms TraceChart.bor TraceChart.haar

open private prod_extend from Langlands.Covering.KazhdanPatterson.KPTraceDistributionBlock
variable {V : Finset (Global.FinitePlace K)}
local notation "W" => {v // v ∉ V}
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "Z" => Subgroup.center C.datum.cocycle.Extension
local notation "tame" => kpNumberFieldTamePlaces (K := K) n
local notation "E" => fun z : V => (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension
local notation "j" => fun z : V => kpFinitePlaceTwistedAdelicEmbedding hζ z.val c C.hc C.ρ C.hJ C.s C.hs
local notation "i₀" => fun w : Global.FinitePlace K => (Sum.inl w : KTheory.NumberFieldPlace K)

namespace CorrectedPlaces
variable {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)}
  {hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n}
  {δ : ∀ w : {v // v ∉ V}, (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension →*
    rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion}
  (hδ : C.CorrectedPlaces Ω V T₀ hv δ)

private local instance (w : Global.FinitePlace K) : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K w).Completion) :=
  Fintype.ofFinite _

private theorem positiveChart
    [∀ z : V, TopologicalSpace ((E) z)] [∀ z, IsTopologicalGroup ((E) z)]
    [∀ z, T2Space ((E) z)] [∀ z, LocallyCompactSpace ((E) z)] [∀ z, TotallyDisconnectedSpace ((E) z)]
    [∀ z, MeasurableSpace ((E) z)] [∀ z, BorelSpace ((E) z)]
    (μ : ∀ z, Measure ((E) z)) [∀ z, (μ z).IsHaarMeasure]
    [∀ i : Y, MeasurableSpace (Subgroup.center ((B) i))]
    (p : ∀ i : Y, Measure (Subgroup.center ((B) i))) (b : V → ℝ≥0) (hb : ∀ z, 0 < b z)
    (w : Global.FinitePlace K) :
    letI := C.topology
    letI := C.group
    ∀ [∀ i : Y, BorelSpace (Subgroup.center ((B) i))] [∀ i, (p i).IsHaarMeasure],
    (∀ z : V, IsHomeomorph (C.traceLocalEquiv z.val).symm) →
    ∃ (d : C.TraceChart ((i₀) w)) (a : ℂ), IsKPPositiveWeight a ∧
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {A : Set (Submodule ℂ (Lp ℂ 2 ν))} (X : hδ.traceIndex C hν A)
      (f : ∀ z : V, SchwartzBruhat ((E) z)) (u : ∀ i, (B) i → ℂ),
    (∀ z : V, u ((i₀) z.val) = C.kpTraceSelectedFactor z.val (b z) (f z)) →
    (∀ z : W, u ((i₀) z.val) = C.correctedCoverUnit z.val (p ((i₀) z.val)) (hδ.2.2 z).1.equiv) →
    C.LocalDistribution ((i₀) w) d.μ d.e hν X.val (u ((i₀) w))
      (a * (if hw : w ∈ V then kpIsotypicCharacter (μ ⟨w,hw⟩) hν ((j) ⟨w,hw⟩) X.val (f ⟨w,hw⟩) else 1)) := by
  let := C.topology
  let := C.group
  intro _ _ ht
  obtain ⟨_,_,_,ht₂,hsc,_,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  have : T2Space ((B) ((i₀) w)) := ht₂ _
  by_cases hw : w ∈ V
  · let z : V := ⟨w,hw⟩
    have he := ht z
    let e := (C.traceLocalEquiv z.val).symm
    let t : (B) ((i₀) z.val) ≃ₜ* (E) z :=
      ⟨e,he.continuous,e.toEquiv.continuous_symm_iff.mpr he.isOpenMap⟩
    have : SecondCountableTopology ((B) ((i₀) z.val)) := hsc _
    have : SecondCountableTopology ((E) z) := t.symm.toHomeomorph.secondCountableTopology
    let d : C.TraceChart ((i₀) w) :=
      { G := (E) z, μ := μ z, e := C.traceLocalEquiv z.val,
        he := t.symm.isHomeomorph }
    have hn := IsKPPositiveWeight.nnreal (hb z)
    refine ⟨d,b z,hn,?_⟩
    intro ν hν _ A X f u h _
    rw [dite_eq_left hw, h z]
    exact C.selectedDistribution z.val (μ z) (b z) (f z) he hν X.property.2.1
  · let z : W := ⟨w,hw⟩
    let D := C.tameSplit z.val (hv z)
    let F := (HeightOneSpectrum.adicAbv K z.val).Completion
    let := D.topology
    have := D.isTopologicalGroup
    have := LocalFieldTopology.generalLinear_t2Space F (r+1)
    have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    have := D.t2Space
    have := D.locallyCompactSpace
    have := D.totallyDisconnectedSpace
    have := localSplit_secondCountableTopology ((σ₀) z) D
    let : MeasurableSpace ((σ₀) z).Extension := borel _
    have : BorelSpace ((σ₀) z).Extension := ⟨rfl⟩
    let d : C.TraceChart ((i₀) w) :=
      { G := ((σ₀) z).Extension, μ := Measure.haar, e := hδ.coordinate C z,
        he := hδ.coordinate_homeo C z }
    obtain ⟨a,ha,hd⟩ := hδ.positiveUnitDistribution C z (p ((i₀) z.val)) Measure.haar
    refine ⟨d,a,ha,?_⟩
    intro ν hν _ A X f u _ h
    rw [dite_eq_right hw,mul_one,h z]
    exact hd hν X

/-- The charts and the positive multiplier are independent of the tests and summands. -/
theorem exists_positiveDistributionBlock {T : Finset (Global.FinitePlace K)} (hT : T₀ ⊆ T)
    [∀ z : V, TopologicalSpace ((E) z)] [∀ z, IsTopologicalGroup ((E) z)]
    [∀ z, T2Space ((E) z)] [∀ z, LocallyCompactSpace ((E) z)] [∀ z, TotallyDisconnectedSpace ((E) z)]
    [∀ z, MeasurableSpace ((E) z)] [∀ z, BorelSpace ((E) z)]
    (μ : ∀ z, Measure ((E) z)) [∀ z, (μ z).IsHaarMeasure]
    [∀ i : Y, MeasurableSpace (Subgroup.center ((B) i))]
    (p : ∀ i : Y, Measure (Subgroup.center ((B) i))) (b : V → ℝ≥0) (hb : ∀ z, 0 < b z) :
    letI := C.topology
    letI := C.group
    ∀ [∀ i : Y, BorelSpace (Subgroup.center ((B) i))] [∀ i, (p i).IsHaarMeasure],
    (∀ z : V, IsHomeomorph (C.traceLocalEquiv z.val).symm) →
    ∃ (l : ℕ) (v : Fin l ↪ Y), (∀ i, v i ∉ kpArchimedeanPlaces K) ∧
      (∀ w ∈ T, Sum.inl w ∈ Set.range v) ∧
    ∃ (d : ∀ i, C.TraceChart (v i)) (a : ℂ), IsKPPositiveWeight a ∧
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {A : Set (Submodule ℂ (Lp ℂ 2 ν))} (X : hδ.traceIndex C hν A)
      (f : ∀ z : V, SchwartzBruhat ((E) z)) (u : ∀ i, (B) i → ℂ),
    (∀ z : V, u ((i₀) z.val) = C.kpTraceSelectedFactor z.val (b z) (f z)) →
    (∀ z : W, u ((i₀) z.val) = C.correctedCoverUnit z.val (p ((i₀) z.val)) (hδ.2.2 z).1.equiv) →
    C.DistributionBlock v d hν X.val u (a * C.isotypicProduct μ hν X.val f) := by
  let := C.topology
  let := C.group
  intro _ _ ht
  choose d a ha using fun w => positiveChart C hδ μ p b hb w ht
  let e := T.equivFin.symm
  let v : Fin T.card ↪ Y := ⟨fun i => Sum.inl (e i).val,fun _ _ h =>
    e.injective (Subtype.ext (Sum.inl.inj h))⟩
  refine ⟨T.card,v,fun i => inl_notMem_kpArchimedeanPlaces (e i).val,?_,
    fun i => d (e i).val,∏ i, a (e i).val,IsKPPositiveWeight.prod (fun i _ => (ha (e i).val).1),?_⟩
  · intro w hw
    obtain ⟨i,hi⟩ := e.surjective ⟨w,hw⟩
    exact ⟨i,congrArg (fun z : T => (i₀) z.val) hi⟩
  intro ν hν _ A X f u h₁ h₂
  let χ := fun z : V => kpIsotypicCharacter (μ z) hν ((j) z) X.val (f z)
  let χ₀ := fun z : T => if hz : z.val ∈ V then χ ⟨z.val,hz⟩ else 1
  refine ⟨fun i => a (e i).val * χ₀ (e i),fun i => (ha (e i).val).2 hν X f u h₁ h₂,?_⟩
  rw [Finset.prod_mul_distrib, Equiv.prod_comp e χ₀]
  exact congrArg ((∏ i, a (e i).val) * ·) (prod_extend (hδ.1.trans hT) χ)

end CorrectedPlaces
end Langlands.KazhdanPatterson.KPTraceCoverData

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.IsotypicTrace Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis
open Langlands.TraceFormula.RestrictedTensor kpTraceCentreCoordinates
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction
open Langlands.Automorphic Langlands.TraceFormula
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

local notation "D" => C.datum
local notation "Y" => KTheory.NumberFieldPlace K
local notation "B" => fun i => NormalizedTwoCocycle.Extension ((D).localCocycle i)
local notation "L" => fun i => GeneralLinear (r+1) (KTheory.placeCompletion K i)
local notation "P" => ∀ i : ↥(kpArchimedeanPlaces K), (B) i.val
local notation "σ" => C.rationalLift
local notation "Q" => KPAutomorphicQuotient D σ
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
private local instance weightMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance weightBorel : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "S" => kpArchimedeanPlaces K
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "d₀" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)

variable {V : Finset (Global.FinitePlace K)}
local notation "E" => fun z : V => (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension
local notation "i₀" => fun w : Global.FinitePlace K => (Sum.inl w : KTheory.NumberFieldPlace K)

namespace CorrectedPlaces
variable {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)}
  {hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n}
  {δ : ∀ w : {v // v ∉ V}, (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension →*
    rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion}
  (hδ : C.CorrectedPlaces Ω V T₀ hv δ)
  [∀ i : KTheory.NumberFieldPlace K, MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K i)))]
  [∀ i : KTheory.NumberFieldPlace K, MeasurableSpace (Subgroup.center (C.datum.localCocycle i).Extension)]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [Fintype ↥(kpArchimedeanPlaces K)]
  [MeasurableSpace (∀ i : ↥(kpArchimedeanPlaces K), (C.datum.localCocycle i.val).Extension)]
  [∀ z : V, TopologicalSpace (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension]
  [∀ z : V, IsTopologicalGroup (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension]
  [∀ z : V, T2Space (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension]
  [∀ z : V, LocallyCompactSpace (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension]
  [∀ z : V, TotallyDisconnectedSpace (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension]
  [∀ z : V, MeasurableSpace (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension]
  [∀ z : V, BorelSpace (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension]

private local instance (y : Global.FinitePlace K) :
    Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K y).Completion) := Fintype.ofFinite _

/-- The corrected weight formula holds with one strictly positive weight for
all central summands and every allowed tensor operator. -/
def HasPositiveWeightFormula (m₀ : Measure ℝ≥0ˣ) (t : ℂ) (dg : Measure M) (ρ : Measure (Subgroup.center M))
    (ψ : Subgroup.center M →* ℂˣ) (z : Subgroup.center M → ℂ) (α : Measure (P))
    (m : ∀ i : Y, Measure (Subgroup.center ((L) i))) (p : ∀ i : Y, Measure (Subgroup.center ((B) i)))
    (μ : ∀ y, Measure ((E) y)) [∀ y, (μ y).IsHaarMeasure] (b : V → ℝ≥0) : Prop :=
  ∃ s : ℂ, IsKPPositiveWeight s ∧ hδ.WeightFormula C m₀ t dg ρ ψ z α m p μ b s

set_option backward.isDefEq.respectTransparency false in
/-- A realized family of tensors admits a common positive scale on the corrected spectrum. -/
theorem exists_positiveWeightFormula [MeasurableSpace (Subgroup.center H)]
    {m₀ : Measure ℝ≥0ˣ} {ν₀ : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ i : Y, Measure (Subgroup.center ((L) i))} {p : ∀ i : Y, Measure (Subgroup.center ((B) i))}
    {a t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ i : Y, Subgroup.center ((L) i) →* ℂˣ} {η : ∀ i : Y, Subgroup.center ((B) i) →* ℂˣ}
    (h : C.RealizesTensor m₀ ν₀ ρ m p a t χ Ω ψ ξ η) (ht : IsKPPositiveWeight t) [m₀.IsHaarMeasure]
    [∀ i : Y, BorelSpace (Subgroup.center ((L) i))] [∀ i, (m i).IsHaarMeasure]
    {w : Subgroup.center H → ℂ} {z : Subgroup.center M → ℂ} (hw : C.Cutoffs w z)
    (dg : Measure M) (α : Measure (P)) (μ : ∀ y, Measure ((E) y)) [∀ y, (μ y).IsHaarMeasure]
    (b : V → ℝ≥0) (hb : ∀ y, 0 < b y) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ [∀ i : Y, BorelSpace (Subgroup.center ((B) i))] [∀ i, (p i).IsHaarMeasure]
      [BorelSpace (P)] [α.IsHaarMeasure] [BorelSpace M] [dg.IsHaarMeasure] [ρ.IsHaarMeasure],
    (∀ y : V, IsHomeomorph (C.traceLocalEquiv y.val).symm) →
    hδ.HasPositiveWeightFormula C m₀ t dg ρ ψ z α m p μ b := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ _ _ _ he
  obtain ⟨T,hT,hn⟩ := (h.averages C).exists_normalizedBlock C T₀
  obtain ⟨l,v,hv',hsub,d,k,hk,hblock⟩ := hδ.exists_positiveDistributionBlock C hT μ p b hb he
  have ho (i : Y) (hi : i ∉ Set.range v ∪ S) : IsCompact ((D).liftedLevel i : Set ((B) i)) ∧
      IsOpen ((D).liftedLevel i : Set ((B) i)) := by
    cases i with
    | inr y => exact (hi (Or.inr (inr_mem_kpArchimedeanPlaces y))).elim
    | inl y =>
      have hy : y ∉ V := fun hy => hi (Or.inl (hsub y (hT (hδ.1 hy))))
      exact C.tameLevel_compact_open y (hv ⟨y,hy⟩)
  have hω (x : Z) (y : Subgroup.center M) (hy : q x.val = y.val) : ψ y = Ω x := by
    have hx : kpTraceCentreSnd d₀ x = y := by
      apply Subtype.ext
      change (d₀ x.val).2 = y.val
      rw [kpTraceCoverSplit_apply]
      exact hy
    rw [← hx]
    exact h.2.2.1 x
  obtain ⟨s,hs,hformula⟩ := C.exists_positiveBlockScale v hv' d α dg ρ m₀ t ht ho Ω ψ (h.rational C).2 hω z hw.2
  refine ⟨s * k,hs.mul hk,?_⟩
  intro ν hν _ A X hX f F hF hU g hg u hu U R hR
  obtain ⟨h₁,h₂⟩ := hU.outside C hδ hT v hsub hn
  have h₃ := hblock hν X g F hg (fun y => (hU y).2)
  exact (hformula hν X.property.1 X.property.2.1 hX (hδ.outsideLine C hT v hsub hν X)
    hF h₁ h₂ h₃ hu R hR).trans (by rw [mul_assoc s, mul_assoc k])

end CorrectedPlaces
end Langlands.KazhdanPatterson.KPTraceCoverData
