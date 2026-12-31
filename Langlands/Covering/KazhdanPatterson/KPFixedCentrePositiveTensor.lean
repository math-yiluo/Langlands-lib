import Langlands.Covering.KazhdanPatterson.KPTraceCommonTensor
import Langlands.Covering.KazhdanPatterson.KPTraceSourceCharacters

/-! # Strictly positive normalizations of the two adelic tensors -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 450000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Filter
open scoped RestrictedProduct Classical
open private exists_reference_at from Langlands.Covering.KazhdanPatterson.KPTraceCentreNormalization
open private mk_reference support_pullback from Langlands.Covering.KazhdanPatterson.KPTracePairedReference

section Reference
variable {ι : Type} {R A : ι → Type} {U : ∀ i, Set (R i)} {Z : Type}
  [∀ i, TopologicalSpace (R i)] [TopologicalSpace Z] [MeasurableSpace Z]

/-- Real mass of the pulled back product of local reference functions. -/
def kpTraceReferenceMass (μ : Measure Z) (p : Z → Πʳ i, [R i, U i]) (f : ∀ i, R i → ℝ) : ℝ :=
  ∫ y, kpTraceRestrictedTest U f (p y) ∂μ

/-- Proper projections agreeing at the identity admit local Haar measures
and a reference of strictly positive mass. -/
theorem exists_positive_projectedReference [∀ i, T2Space (R i)] [∀ i, LocallyCompactSpace (R i)]
    [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, IsTopologicalGroup (A i)]
    [∀ i, T2Space (A i)] [∀ i, LocallyCompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [One Z] [T2Space Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    {p : Z → Πʳ i, [R i, U i]} (hp : IsProperMap p)
    {a : ∀ i, A i → R i} (ha : ∀ i, IsProperMap (a i)) (he : ∀ i, p 1 i = a i 1)
    (hU : ∀ᶠ i in cofinite, IsCompact (U i) ∧ IsOpen (U i)) :
    ∃ (m : ∀ i, Measure (A i)) (c : ℝ), (∀ i, (m i).IsHaarMeasure) ∧ 0 < c ∧
      kpTraceProjectedReference U a m p μ c := by
  choose f hf hk hn hz ht using fun i => exists_reference_at (U i) (p 1 i)
  have ht' := (hU.and (p 1).eventually).mono fun i hi => ht i hi.1.1 hi.1.2 hi.2
  let m := fun i => kpTraceNormalizedHaar (fun y => f i (a i y))
  have hm (i : ι) := kpTraceNormalizedHaar_spec ((hf i).comp (ha i).continuous)
    (support_pullback (ha i) (hk i)) (fun y => hn i (a i y)) (by simpa [Function.comp, ← he i] using hz i)
  have h1 (i : ι) : (∫ y, f i (a i y) ∂m i) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_one]
    exact (hm i).2
  obtain ⟨h0, h⟩ := mk_reference μ hp 1 m ha hf hk hn hz h1 ht'
  have hnn : 0 ≤ kpTraceReferenceMass μ p f :=
    integral_nonneg fun y => finprod_nonneg fun i => hn i (p y i)
  exact ⟨m, kpTraceReferenceMass μ p f, fun i => (hm i).1,
    lt_of_le_of_ne hnn (Complex.ofReal_ne_zero.mp h0).symm, h⟩

end Reference

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
open private RestrictedProductCocycleData.proper_projection from
  Langlands.Covering.KazhdanPatterson.KPTraceCoverTensor
open private closed_centre_set from Langlands.Covering.KazhdanPatterson.KPTraceCentrePowerProper
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxRecDepth 8192
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "d" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
local notation "e" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "χₗ" => restriction (MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv Q)) (linear_centre Q) e
local notation "ηₗ" => restriction (D).coverMap (D).coverMap_mem_center_iff d
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val

local notation "G" => AdelicGL K (r+1)

/-- Choose the local measures and two positive real scalars before specifying
central characters. No equality between the two scalars is required. -/
theorem exists_positivePlaceTensor [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    [BorelSpace (Subgroup.center H)] [∀ w : V, BorelSpace (Subgroup.center ((L) w))]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] [α.IsMulRightInvariant]
    (ν : Measure (Subgroup.center H)) [ν.IsHaarMeasure] (ρ : Measure (Subgroup.center M)) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    ∀ [BorelSpace (Subgroup.center M)] [ρ.IsHaarMeasure] [∀ w : V, BorelSpace (Subgroup.center (B w))],
    ∃ (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
      (b t : ℝ), (∀ w, (m w).IsHaarMeasure) ∧ (∀ w, (p w).IsHaarMeasure) ∧ 0 < b ∧ 0 < t ∧
      ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ), Compat χ Ω →
        (∀ x : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K x) = 1) →
        ∃ ψ ξ η, C.PlaceCharacters χ Ω ξ η ∧ C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _
  obtain ⟨hl,hl',hl'',hb,hb',hb'',hg,hg',hg'',hh,he,he',he'',hq,hq',hq''⟩ :=
    C.tensorTopology (Nat.succ_ne_zero r)
  let : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  have : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  let : MeasurableSpace (Subgroup.center G) := borel _
  let : BorelSpace (Subgroup.center G) := ⟨rfl⟩
  let : MeasurableSpace Z := borel _
  let : BorelSpace Z := ⟨rfl⟩
  let := kpTraceSplitCentreMeasure_haar e α ν
  let := kpTraceSplitCentreMeasure_haar d α ρ
  have hK := kpTrace_compact_open_levels (K := K) n (r+1)
  have ha (i : V) : IsProperMap (fun z : Subgroup.center ((L) i) => z.val ^ (1 : ℕ)) := by
    simp only [pow_one]
    exact closed_centre_set.isClosedEmbedding_subtypeVal.isProperMap
  have hlin : IsProperMap (fun z : Subgroup.center G => (Q).symm (z.val ^ (1 : ℕ))) := by
    simp only [pow_one]
    exact (Q).symm.toHomeomorph.isProperMap.comp closed_centre_set.isClosedEmbedding_subtypeVal.isProperMap
  have hπ (i : V) : IsProperMap (fun z : Subgroup.center (B i) => projection ((D).localCocycle i) z.val) :=
    (RestrictedProductCocycleData.proper_projection _ (C.proj i)).comp
      closed_centre_set.isClosedEmbedding_subtypeVal.isProperMap
  have hcov : IsProperMap (fun z : Z => projection (D).cocycle z.val) :=
    (RestrictedProductCocycleData.proper_projection (D).cocycle
      ((D).adelicProjection_isLocalHomeomorph C.levels C.proj)).comp
      closed_centre_set.isClosedEmbedding_subtypeVal.isProperMap
  have : ∀ i : V, LocallyCompactSpace (Subgroup.center ((L) i)) :=
    fun _ => closed_centre_set.locallyCompactSpace
  have : ∀ i : V, LocallyCompactSpace (Subgroup.center (B i)) :=
    fun _ => closed_centre_set.locallyCompactSpace
  obtain ⟨m,b,hm,hb₀,hlin'⟩ := exists_positive_projectedReference
    (kpTraceSplitCentreMeasure e α ν) hlin ha (fun i => by simp) hK
  obtain ⟨p,t,hp,ht₀,hcov'⟩ := exists_positive_projectedReference
    (kpTraceSplitCentreMeasure d α ρ) hcov hπ (fun i => by simp) hK
  have hL := kpTrace_linear_reference_tensor Q e α ν 1 m (Complex.ofReal_ne_zero.mpr hb₀.ne') hlin'
    (Filter.Eventually.of_forall fun _ _ => by rw [pow_one]) hK
  have hB := (D).kpTrace_cover_reference_tensor C.levels d α ρ p (Complex.ofReal_ne_zero.mpr ht₀.ne')
    hcov' C.proj hK
  refine ⟨m,p,b,t,hm,hp,hb₀,ht₀,?_⟩
  intro χ Ω hc hχ
  obtain ⟨ψ,hψ,hΩ,hε,hη⟩ := C.exists_kpTrace_quotient_character χ Ω hc
  have hξ := kpTrace_linear_restriction n (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom hχ
  refine ⟨ψ,χₗ ((ω) χ),ηₗ ψ,⟨hξ,fun _ _ => hΩ _⟩,hc,hψ,hΩ,fun v => hξ (.inl v),hη,?_⟩
  rintro f u ⟨hf,hfc,ht,hu,huc,huk,hs⟩
  obtain ⟨hfC,hfk,hf1,hfP⟩ := hL ((ω) χ) (kpTraceLinearCharacter_continuous (Nat.succ_pos r)
    (centralIdeleCharacter K χ).continuous) f hf hfc ht
  obtain ⟨huC,huK,hu1,huP⟩ := hB ψ hψ C.ε.val⁻¹ (fun a => by rw [hε]; exact inv_mul_cancel _) u hu huc huk hs
  obtain ⟨hF,hFK⟩ := kpTraceNormalizedSplit_test e α b hfC hfk
  obtain ⟨hU,hUK⟩ := kpTraceNormalizedSplit_test d α t huC huK
  refine ⟨hF,hFK,hU,hUK,kpTraceCoverSplit_antiGenuine D C.levels C.proj (Nat.succ_ne_zero r)
    (fun a => Subtype.ext a.property) α C.ε t hu,
    kpTraceFactoredPair.of_centerAverage D (Nat.succ_ne_zero r) C.ε.val m p (χₗ ((ω) χ))
      (ηₗ ψ) f u _ _ ht hu hs hf1 hu1 ?_ ?_⟩
  · intro a
    have h := hfP ((Q).symm a)
    simp only [ContinuousMulEquiv.apply_symm_apply,kpNumberFieldAdelicLinearHomeomorph_symm_apply] at h
    exact h
  · intro a
    have h := huP a
    rw [kpTraceCoverSplit_apply] at h
    exact h

end KPTraceCoverData
end Langlands.KazhdanPatterson
