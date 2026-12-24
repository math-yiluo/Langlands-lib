import Langlands.Covering.KazhdanPatterson.KPTraceCentrePowerProper
import Langlands.Covering.KazhdanPatterson.KPTraceReferenceTensor

/-! # A common scalar for the linear and covering adelic tensors -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 450000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
open private RestrictedProductCocycleData.proper_projection from
  Langlands.Covering.KazhdanPatterson.KPTraceCoverTensor
open private closed_centre_set from Langlands.Covering.KazhdanPatterson.KPTraceCentrePowerProper

private theorem integrated_projection {G A : Type} [Group G] [CommGroup A]
    [TopologicalSpace G] [IsTopologicalGroup G] (σ : CentralTwoCocycle G A)
    [TopologicalSpace σ.Extension] [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    [MeasurableSpace (Subgroup.center σ.Extension)] [BorelSpace (Subgroup.center σ.Extension)]
    (hπ : Continuous (projection σ)) (q : ℕ)
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center σ.Extension))
    (h : kpTraceProjectedCentre σ q m p) (f : G → ℝ) (hf : Continuous f) :
    (∫ z, f (z.val ^ q) ∂m) = ∫ z, f (projection σ z.val) ∂p := by
  have hπ' : Continuous (kpTraceCentreProjection σ) := (hπ.comp continuous_subtype_val).subtype_mk _
  have hc : Continuous (fun z : Subgroup.center G => f z.val) := hf.comp continuous_subtype_val
  exact (integral_map (continuous_pow (M := Subgroup.center G) q).measurable.aemeasurable
    (μ := m) hc.aestronglyMeasurable).symm.trans ((congrArg
      (fun μ => ∫ z : Subgroup.center G, f z.val ∂μ) h.symm).trans
        (integral_map hπ'.measurable.aemeasurable hc.aestronglyMeasurable))

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
set_option maxRecDepth 8192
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
local notation "E" => (D).cocycle.Extension
local notation "q₀" => n / kpCenterDegree (r+1) n c
local notation "J" => adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) (r+1)

/-- Equality of the projected global centre integrals in split coordinates. -/
def ProjectedSplitCentres [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    (α : Measure ℝ≥0ˣ) (ν : Measure (Subgroup.center H)) (ρ : Measure (Subgroup.center M)) : Prop :=
  letI := C.topology
  letI := C.group
  letI := (D).adelicTopology
  letI : MeasurableSpace (Subgroup.center G) := borel _
  letI : MeasurableSpace Z := borel _
  ∀ f : G → ℝ, Continuous f →
    (∫ z, f (z.val ^ (q₀)) ∂kpTraceSplitCentreMeasure e α ν) =
      ∫ z, f (kpNumberFieldAdelicProjection D z.val) ∂kpTraceSplitCentreMeasure d α ρ

/-- A common normalization for prescribed local measures and the split centre measures. -/
def CommonTensorStatement [IsTotallyComplex K] : Prop :=
  ∀ [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    [BorelSpace (Subgroup.center H)] [∀ w : V, BorelSpace (Subgroup.center ((L) w))]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] [α.IsMulRightInvariant]
    (ν : Measure (Subgroup.center H)) [ν.IsHaarMeasure] (ρ : Measure (Subgroup.center M))
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    [∀ w, (m w).IsHaarMeasure],
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    ∀ [BorelSpace (Subgroup.center M)] [ρ.IsHaarMeasure] [∀ w : V, BorelSpace (Subgroup.center (B w))]
      [∀ w, (p w).IsHaarMeasure], C.ProjectedMeasures m p → C.ProjectedSplitCentres α ν ρ →
    ∃ b : ℂ, b ≠ 0 ∧ ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ), Compat χ Ω →
      (∀ x : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K x) = 1) →
      ∃ ψ, C.RealizesRestrictedTensor α ν ρ m p b b χ Ω ψ

theorem commonTensor [IsTotallyComplex K] : C.CommonTensorStatement := by
  intro _ _ _ _ _ _ α _ _ ν _ ρ m p _
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ hmp hglob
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
  have hj : 0 < (q₀) := by
    apply Nat.pos_of_ne_zero
    intro h
    have he := Nat.mul_div_cancel' (kpCenterDegree_dvd (r+1) n c)
    rw [h,mul_zero] at he
    exact NeZero.ne n he.symm
  have ha (i : V) : IsProperMap (fun z : Subgroup.center ((L) i) => z.val ^ (q₀)) :=
    closed_centre_set.isClosedEmbedding_subtypeVal.isProperMap.comp
      (kpTrace_local_centre_pow_proper i r _ hj)
  have hπ (i : V) : IsProperMap (fun z : Subgroup.center (B i) => projection ((D).localCocycle i) z.val) :=
    (RestrictedProductCocycleData.proper_projection _ (C.proj i)).comp
      closed_centre_set.isClosedEmbedding_subtypeVal.isProperMap
  have hlin : IsProperMap (fun z : Subgroup.center G => (Q).symm (z.val ^ (q₀))) :=
    (Q).symm.toHomeomorph.isProperMap.comp (closed_centre_set.isClosedEmbedding_subtypeVal.isProperMap.comp
      (kpTraceCentrePowerProper K r _ hj))
  have hcov : IsProperMap (fun z : Z => projection (D).cocycle z.val) :=
    (RestrictedProductCocycleData.proper_projection (D).cocycle
      ((D).adelicProjection_isLocalHomeomorph C.levels C.proj)).comp
      closed_centre_set.isClosedEmbedding_subtypeVal.isProperMap
  have hu : ∀ᶠ i : V in cofinite, IsCompact (J i : Set ((L) i)) ∧ IsOpen (J i : Set ((L) i)) ∧
      m i {z | z.val ^ (q₀) ∈ J i} = 1 := by
    filter_upwards [hmp.2,hK] with i hi hi'
    exact ⟨hi'.1,hi'.2,(congrArg (m i) (Set.ext hi.2.2)).trans hi.1⟩
  obtain ⟨b,hb₀,hlin',hcov'⟩ := kpTracePairedReference
    (kpTraceSplitCentreMeasure e α ν) (kpTraceSplitCentreMeasure d α ρ) m p
    (fun _ => 1) 1 1 ha hπ hlin hcov
    (fun i => by simp) (fun i => by simp) hu
    (fun i => integrated_projection _ (C.proj i).continuous _ _ _ (hmp.1 i)) (by
      intro f hf
      have hh' := hglob (fun x => f ((Q).symm x)) (hf.comp (Q).symm.continuous)
      simp only [kpNumberFieldAdelicProjection_apply,ContinuousMulEquiv.symm_apply_apply] at hh'
      exact hh')
  have hL := kpTrace_linear_reference_tensor Q e α ν (q₀) m hb₀ hlin'
    (hmp.2.mono fun _ hi => hi.2.2) hK
  have hB := (D).kpTrace_cover_reference_tensor C.levels d α ρ p hb₀ hcov' C.proj hK
  refine ⟨b,hb₀,?_⟩
  intro χ Ω hc hχ
  obtain ⟨ψ,hψ,hΩ,hε,hη⟩ := C.exists_kpTrace_quotient_character χ Ω hc
  refine ⟨ψ,?_⟩
  unfold RealizesRestrictedTensor
  rw [← linear_tensor_restriction n χ hχ, ← C.cover_tensor_restriction Ω ψ hΩ]
  refine ⟨hc,hψ,hΩ,?_,hη,?_⟩
  · intro v z
    exact kpTrace_linear_restriction n (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom hχ _ z
  · rintro f u ⟨hf,hfc,ht,hu,huc,huk,hs⟩
    obtain ⟨hfC,hfk,hf1,hfP⟩ := hL ((ω) χ) (kpTraceLinearCharacter_continuous (Nat.succ_pos r)
      (centralIdeleCharacter K χ).continuous) f hf hfc ht
    obtain ⟨huC,huK,hu1,huP⟩ := hB ψ hψ C.ε.val⁻¹ (fun a => by rw [hε]; exact inv_mul_cancel _) u hu huc huk hs
    obtain ⟨hF,hFK⟩ := kpTraceNormalizedSplit_test e α b hfC hfk
    obtain ⟨hU,hUK⟩ := kpTraceNormalizedSplit_test d α b huC huK
    refine ⟨hF,hFK,hU,hUK,kpTraceCoverSplit_antiGenuine D C.levels C.proj (Nat.succ_ne_zero r)
      (fun a => Subtype.ext a.property) α C.ε b hu,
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
