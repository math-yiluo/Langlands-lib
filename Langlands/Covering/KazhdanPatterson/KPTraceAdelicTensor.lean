import Langlands.Covering.KazhdanPatterson.KPTraceCoverSplit
import Langlands.Covering.KazhdanPatterson.KPTraceTensorUnit
import Langlands.Covering.KazhdanPatterson.KPLocalSphericalJacquetIntegral

/-! # Factored pairs of adelic tensor averages -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe w
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter Global TraceFormula KTheory NumberField IsDedekindDomain
open scoped NNReal Classical RestrictedProduct
open NormalizedTwoCocycle.Extension (projection inl)
open kpTraceCentreCoordinates
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "L" => fun v => GeneralLinear r (KTheory.placeCompletion K v)
local notation "J" => adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n r

variable (n r) in
theorem kpTrace_compact_open_levels :
    ∀ᶠ v : V in cofinite, IsCompact (J v : Set ((L) v)) ∧ IsOpen (J v : Set ((L) v)) := by
  have h : ∀ᶠ v : V in cofinite, v ∉ Set.range Sum.inr :=
    (Set.finite_range _).compl_mem_cofinite
  filter_upwards [h,eventually_adelicTameLinearLevel_eq (K := K) n r] with v hv hJ
  rw [hJ]
  cases v with
  | inr v => exact (hv ⟨v,rfl⟩).elim
  | inl v =>
    have : T2Space (KTheory.placeCompletion K (.inl v)) :=
      inferInstanceAs (T2Space (HeightOneSpectrum.adicAbv K v).Completion)
    exact ⟨GeneralLinearGroup.isCompact_integralSubgroup _ _ (isCompact_kpNumberFieldIntegralRings_inl v),
      GeneralLinearGroup.isOpen_integralSubgroup _ _ (isOpen_kpNumberFieldIntegralRings _)⟩

variable {A : Type w} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
open AdelicBlockDeterminantCharacter AdelicGroupPoints
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D hOpen hπ
local notation "E" => D.cocycle.Extension
local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "P" => kpNumberFieldAdelicProjection D
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology
variable (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
local notation "B" => fun v => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "d" => kpTraceCoverSplit D hOpen hπ hr hA
local notation "e" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) hr)
local notation "χₗ" => restriction (MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv Q)) (linear_centre Q) e
local notation "ηₗ" => restriction D.coverMap D.coverMap_mem_center_iff d

/-- Ordinary tensor on the determinant norm one group with a fixed global normalization. -/
def kpTraceAdelicLinearTest (n : ℕ) [NeZero n] (α : Measure ℝ≥0ˣ) (c : ℂ)
    (f : ∀ v : V, (L) v → ℂ) : H → ℂ :=
  kpTraceNormalizedSplit e α c (linearTensor (kpNumberFieldAdelicLinearHomeomorph n r) f)

/-- Covering tensor on the split centre quotient with a fixed global normalization. -/
def kpTraceAdelicCoverTest (α : Measure ℝ≥0ˣ) (c : ℂ)
    (u : ∀ v : V, B v → ℂ) : M → ℂ :=
  kpTraceNormalizedSplit d α c (D.restrictedTensor u)

/-- A common choice of local Haar measures and global constants realizes the factored
pair of local central averages for all admissible restricted tensors. -/
theorem exists_kpTraceAdelicTensor
    [∀ v : V, T2Space ((L) v)] [∀ v : V, SecondCountableTopology ((L) v)]
    [∀ v : V, LocallyCompactSpace ((L) v)]
    [∀ v : V, T2Space (B v)] [∀ v : V, SecondCountableTopology (B v)]
    [∀ v : V, LocallyCompactSpace (B v)]
    [∀ v : V, MeasurableSpace (Subgroup.center ((L) v))]
    [∀ v : V, BorelSpace (Subgroup.center ((L) v))]
    [∀ v : V, MeasurableSpace (Subgroup.center (B v))]
    [∀ v : V, BorelSpace (Subgroup.center (B v))]
    [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] [LocallyCompactSpace H]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace (Subgroup.center H)] [BorelSpace (Subgroup.center H)]
    [MeasurableSpace (Subgroup.center M)] [BorelSpace (Subgroup.center M)]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] [α.IsMulRightInvariant]
    (ν : Measure (Subgroup.center H)) [ν.IsHaarMeasure]
    (ρ : Measure (Subgroup.center M)) [ρ.IsHaarMeasure] :
    ∃ (m : ∀ v : V, Measure (Subgroup.center ((L) v))) (μ : ∀ v : V, Measure (Subgroup.center (B v)))
      (b c : ℂ), (∀ v, (m v).IsHaarMeasure) ∧ (∀ v, (μ v).IsHaarMeasure) ∧ b ≠ 0 ∧ c ≠ 0 ∧
      ∀ (ω : Subgroup.center H →* ℂˣ) (η : Subgroup.center M →* ℂˣ) (ε : FaithfulCoefficientCharacter A),
      Continuous ω → Continuous η → (∀ a, η (kpTraceCentreSnd d (D.kpTraceCoefficient a)) = ε.val a) →
      ∀ (f : ∀ v : V, (L) v → ℂ) (u : ∀ v : V, B v → ℂ),
      (∀ v, Continuous (f v)) → (∀ v, HasCompactSupport (f v)) →
      (∀ᶠ v in cofinite, ∀ x, f v x = if x ∈ J v then 1 else 0) →
      D.IsGenuineLocalFactors ε.val⁻¹ u → (∀ v, Continuous (u v)) → (∀ v, HasCompactSupport (u v)) →
      (∀ᶠ v in cofinite, ∀ x, u v x ≠ 0 → x.right ∈ J v) →
      let F := kpTraceAdelicLinearTest hr n α b f
      let U := kpTraceAdelicCoverTest D hOpen hπ hr hA α c u
      Continuous F ∧ HasCompactSupport F ∧ Continuous U ∧ HasCompactSupport U ∧
      kpTraceAntiGenuine ((q).comp (inl D.cocycle)) ε U ∧
      kpTraceFactoredPair D hr ε.val (fun v => centerAverage (m v) (χₗ ω v) (f v))
        (fun v => centerAverage (μ v) (ηₗ η v) (u v)) (centerAverage ν ω F) (centerAverage ρ η U) := by
  let := D.adelic_isTopologicalGroup hOpen
  let : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  have : SecondCountableTopology H := (Topology.IsEmbedding.subtypeVal (p := fun g : G => g ∈ H)).secondCountableTopology
  have : T2Space H := (Topology.IsEmbedding.subtypeVal (p := fun g : G => g ∈ H)).t2Space
  let : MeasurableSpace (Subgroup.center G) := borel _
  let : BorelSpace (Subgroup.center G) := ⟨rfl⟩
  let : MeasurableSpace (Subgroup.center E) := borel _
  let : BorelSpace (Subgroup.center E) := ⟨rfl⟩
  have hK := kpTrace_compact_open_levels (K := K) n r
  obtain ⟨m,b,hm,hb,hL⟩ := exists_kpTrace_normalized_linear_tensor Q e α ν hK
  obtain ⟨μ,c,hμ,hc,hB⟩ := D.exists_kpTrace_normalized_cover_tensor hOpen d α ρ hπ hK
  refine ⟨m,μ,b,c,hm,hμ,hb,hc,?_⟩
  intro ω η ε hω hη hε f u hf hfK hfT hu hu' huK huT
  obtain ⟨hfC,hfk,hf1,hfP⟩ := hL ω hω f hf hfK hfT
  obtain ⟨huC,huk,hu1,huP⟩ := hB η hη ε.val⁻¹ (fun a => by rw [hε]; exact inv_mul_cancel _) u hu hu' huK huT
  obtain ⟨hF,hFK⟩ := kpTraceNormalizedSplit_test e α b hfC hfk
  obtain ⟨hU,hUK⟩ := kpTraceNormalizedSplit_test d α c huC huk
  refine ⟨hF,hFK,hU,hUK,kpTraceCoverSplit_antiGenuine D hOpen hπ hr hA α ε c hu,
    kpTraceFactoredPair.of_centerAverage D hr ε.val m μ (χₗ ω) (ηₗ η) f u _ _ hfT hu huT hf1 hu1 ?_ ?_⟩
  · intro a
    have h := hfP ((Q).symm a)
    simp only [ContinuousMulEquiv.apply_symm_apply,kpNumberFieldAdelicLinearHomeomorph_symm_apply] at h
    exact h
  · intro a
    have h := huP a
    rw [kpTraceCoverSplit_apply] at h
    exact h

end Langlands.KazhdanPatterson
