import Langlands.Covering.KazhdanPatterson.KPTraceBlockScale
import Langlands.Covering.KazhdanPatterson.KPTraceCoverBox

/-! # Covering block traces with a prescribed box normalization -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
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
open _root_.Topology
set_option backward.isDefEq.respectTransparency false
section Compression
variable {G P₁ M₁ D₁ : Type}
  [Group G] [TopologicalSpace G]
  [Group P₁] [TopologicalSpace P₁] [MeasurableSpace P₁]
  [Group M₁] [TopologicalSpace M₁] [MeasurableSpace M₁]
  [Group D₁] [TopologicalSpace D₁] [MeasurableSpace D₁] [BorelSpace D₁]
  (e : G ≃ₜ* P₁ × M₁) (α : Measure P₁) (μ : Measure M₁) (β : D₁ →* G) (δ : Measure D₁)
  {Γ₁ : Subgroup M₁} (t : KPTraceCentralTest Γ₁)
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup P₁] [LocallyCompactSpace P₁] [SecondCountableTopology P₁] [BorelSpace P₁]
  [IsTopologicalGroup M₁] [T2Space M₁] [LocallyCompactSpace M₁] [SecondCountableTopology M₁] [BorelSpace M₁]
  [α.IsHaarMeasure] [μ.IsHaarMeasure] [DiscreteTopology (Γ₁.subgroupOf (Subgroup.center M₁))]

private theorem compression_on_range (hb : Continuous β) (η : Measure G) [η.IsHaarMeasure]
    (hmap : η.restrict (β.range : Set G) = δ.map β) (c : ℂ) :
    IsKPCompressionScale e α μ β δ t c (kpSplitActionScale e α μ t η c) := by
  let d := kpSplitActionScale e α μ t η c
  intro s hm H _ _ _ π T hT X hX R hr hR hω k hk hK hz hs a ha
  obtain ⟨U,hU,hu,htr⟩ := ha.smul d
  have he : orthogonalCompression X T = U := by
    ext1 x
    have hz' (z : Subgroup.center M₁) (g : M₁) : R (z.val * g) x = (s.ω z : ℂ) • R g x := by
      rw [map_mul]
      exact hω z _
    rw [kpCut_orthogonalCompression hT hr, hU, s.integral_normalizedSplit e α μ β δ η hb hmap c
      hk hK hz hs (fun g => R g x) (hR x) hz', ← kpSplitActionScale_congr e α μ t η c s hm]
  rw [he]
  exact ⟨hu,htr⟩
end Compression
local notation "E" => (D).cocycle.Extension
local notation "d₀" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)
local notation "π₀" => kpNumberFieldAdelicProjection D
local notation "tame" => kpNumberFieldTamePlaces (K := K) n

/-- The action scalar times the projected volume has a specified value for
all choices of Haar measure on the full covering group. -/
def BoxMass [MeasurableSpace M] (dg : Measure M) (ρ : Measure (Subgroup.center M))
    (m₀ : Measure ℝ≥0ˣ) [m₀.IsHaarMeasure] (t : ℂ) (z : Subgroup.center M → ℂ)
    (W₀ : Set (InfiniteAdelicGL K (r+1))) (a₀ : ℂ) : Prop :=
  letI := C.topology
  letI := C.group
  letI := (D).adelicTopology
  letI := (D).adelic_isTopologicalGroup C.levels
  letI : MeasurableSpace E := borel _
  letI : BorelSpace E := ⟨rfl⟩
  ∀ [LocallyCompactSpace M] [SecondCountableTopology M] [BorelSpace M] [dg.IsHaarMeasure]
    (s : KPTraceCentralTest Γ), s.μ = ρ → s.w = z → ∀ (η : Measure E) [η.IsHaarMeasure],
    MeasurableSet ((π₀) ⁻¹' kpTraceLinearBox W₀) ∧
    kpSplitActionScale d₀ m₀ dg s η t * η.real ((π₀) ⁻¹' kpTraceLinearBox W₀) = a₀

/-- Real volume of the inverse image of the integral subgroup in a local chart. -/
def TraceChart.integralVolume {i : Y} (d : C.TraceChart i) : ℝ :=
  d.μ.real {g | (d.e g).right ∈ GeneralLinearGroup.integralSubgroup (Fin (r+1))
    (kpNumberFieldIntegralRings i)}

variable {l : ℕ} (v : Fin l ↪ KTheory.NumberFieldPlace K)

/-- A single multiplier gives the compression formula for every summand
and satisfies the volume equation of the block. -/
def BlockMassStatement : Prop :=
  ∀ (_hv : ∀ i, v i ∉ S)
    (d : ∀ i, C.TraceChart (v i)) [Fintype ↥(kpArchimedeanPlaces K)] [MeasurableSpace (P)]
    (α : Measure (P)) [MeasurableSpace M] (dg : Measure M) (ρ : Measure (Subgroup.center M))
    (m₀ : Measure ℝ≥0ˣ) [m₀.IsHaarMeasure] (t : ℂ) (_ht : t ≠ 0),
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
    (∀ i ∉ Set.range v ∪ S, i ∈ tame) →
    ∀ (W₀ : Set (InfiniteAdelicGL K (r+1))) (a₀ : ℂ), C.BoxMass dg ρ m₀ t z W₀ a₀ →
    ∃ b : ℂ, b ≠ 0 ∧
    b * ((∏ i, (TraceChart.integralVolume C (d i) : ℂ)) *
      α.real ((D).kpBlockInfinite ⁻¹' W₀)) = a₀ ∧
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
    kpDiscreteTraceWeight A T X = b * (a * u)

theorem blockMass : C.BlockMassStatement v := by
  intro hv d _ _ α _ dg ρ m₀ _ t ht
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
  let := Langlands.TraceFormula.discreteTopology_subgroupOf Γ (Subgroup.center M)
  intro _ _ _ _ _ ho Ω ψ hψ hω z hz htame W₀ a₀ hbox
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
  let : MeasurableSpace E := borel _
  have : BorelSpace E := ⟨rfl⟩
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let δ := compactProbabilityHaar Z₀
  let μ := fun i => (d i).μ
  have : ∀ i, (μ i).IsHaarMeasure := fun i => (d i).haar
  obtain ⟨hb,hm⟩ := (D).kpTestBlock_maps e hv (fun i hi => (ho i hi).2)
  obtain ⟨η,hη,hmap⟩ := exists_kpOpenRangeHaar ((D).kpTestBlock S e)
    ((Measure.pi μ).prod (α.prod δ)) hb hm ((D).kpTestBlock_finite_ker e hv)
  let b := kpSplitActionScale d₀ m₀ dg s₀ η t
  have hc₀ := compression_on_range d₀ m₀ dg _ _ s₀ hb η hmap t
  refine ⟨b,kpSplitActionScale_ne_zero d₀ m₀ dg s₀ η ht,?_,?_⟩
  · obtain ⟨hw,he⟩ := hbox s₀ rfl rfl η
    have hv₀ := (D).kpTraceCoverBox e hv htame μ α δ η hb.measurable hmap W₀ hw
    rw [measureReal_def,hv₀,ENNReal.toReal_mul,ENNReal.toReal_prod,Complex.ofReal_mul,
      Complex.ofReal_prod] at he
    exact he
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
  let : CompleteSpace X := hX.2.1.completeSpace_coe
  let : CompleteSpace W := hW.2.1.completeSpace_coe
  let R₀ := kpSummandQuotientAction D ν hν X hX.2
  have hR (x : X) : Continuous (fun g => R₀ g x) := by
    apply (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous_iff.mpr
    exact (continuous_kpL2RightAction_orbit hν hσ C.levels C.proj (Nat.succ_ne_zero r)
      (fun a => Subtype.ext a.property) x.val).subtype_mk _
  have hNon : (Set.range v ∪ S).Nonempty := (Set.range_nonempty Sum.inr).mono Set.subset_union_right
  refine IsKPCompressionScale.weight _ _ _ _ _ _ hc₀ (s := s) rfl hT.1 hx R₀
    (kpSummandQuotientAction_val hX.2) hR hq hk.cont hk.compact ?_ rfl ?_
  · rw [(D).kpTestBlock_range]
    exact (D).restrictedTensor_zero_off_kpBlockCover hv hF.2.2.2.1 hNon hs
  obtain ⟨hint,Y₀,hY,hy₀,rfl⟩ := harch
  simp only [kpTraceCoverSplit_apply]
  exact kpSummandBlockTrace K n (r+1) _ D σ (Nat.succ_ne_zero r) (fun a => Subtype.ext a.property)
    hσ C.levels C.proj ν hν X hX.2 W hW hlev l v hv hout (fun i => (d i).G) μ e R π hπ hi
    α δ C.ε.val⁻¹ F hF.2.2.2.1 hl y hy _ hint (fun _ => rfl) Y₀ hY hy₀

end Langlands.KazhdanPatterson.KPTraceCoverData
