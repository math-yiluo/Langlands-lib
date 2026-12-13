import Langlands.Covering.KazhdanPatterson.KPTraceCompactTest
import Langlands.Covering.KazhdanPatterson.KPTraceSplitMeasures
import Langlands.Covering.KazhdanPatterson.KPSplitCentreAutomorphicQuotient
import Langlands.Global.NormOneIdeleClassCompact

/-! # Compact representatives of the center modulo rational points -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration
open NormalizedTwoCocycle.Extension (projection inl)
open GeneralLinear (scalar)
open MeasureTheory NumberField AdelicBlockDeterminantCharacter
open scoped NNReal
attribute [local instance] trivialCoefficientAction

open private normalize scalarSection scalarSection_commute continuous_normalize
  normalize_eq_one_iff mem_splitCentre_iff_scalarSection from
  Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "H" => AdelicGL.determinantNormOne K r

/-- The normalized scalar homomorphism of ideles into determinant norm one. -/
def kpTraceNormalizedScalar (K : Type) [Field K] [NumberField K] {r : ℕ} (hr : r ≠ 0) :
    Ideles K →ₜ* AdelicGL.determinantNormOne K r :=
  ⟨(normalize (K := K) hr).comp (AdelicGL.scalar K r).toMonoidHom,
    (continuous_normalize hr).comp (AdelicGL.scalar K r).continuous⟩

theorem kpTraceNormalizedScalar_val (hr : r ≠ 0) (x : Ideles K)
    (hx : x ∈ NormOneIdeleClass.normOneIdeles K) :
    (kpTraceNormalizedScalar K hr x).val = AdelicGL.scalar K r x := by
  change IdeleAbsoluteValue.full K x = 1 at hx
  change (scalarSection (determinantNorm K r (AdelicGL.scalar K r x)))⁻¹ * AdelicGL.scalar K r x = _
  rw [determinantNorm_scalar, hx, one_pow, map_one, inv_one, one_mul]

theorem kpTrace_normOne_center_scalar (hr : r ≠ 0) (z : H) (hz : z ∈ Subgroup.center H) :
    ∃ x ∈ NormOneIdeleClass.normOneIdeles K, AdelicGL.scalar K r x = z.val := by
  have hz' : z.val ∈ Subgroup.center (AdelicGL K r) := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    have he := congrArg Subtype.val (Subgroup.mem_center_iff.mp hz (normalize hr g))
    let t := determinantNorm K r g
    have he' : Commute ((scalarSection t)⁻¹ * g) z.val := he
    rw [show g = scalarSection t * ((scalarSection t)⁻¹ * g) from (mul_inv_cancel_left _ _).symm]
    exact ((scalarSection_commute t z.val).mul_left he').eq
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz'
  obtain ⟨x, hx⟩ := hz'
  change AdelicGL.scalar K r x = z.val at hx
  refine ⟨x, ?_, hx⟩
  change IdeleAbsoluteValue.full K x = 1
  have he : determinantNorm K r z.val = 1 := z.property
  rw [← hx, determinantNorm_scalar] at he
  exact Units.ext ((pow_eq_one_iff_of_nonneg (show 0 ≤ (IdeleAbsoluteValue.full K x).val from bot_le) hr).mp
    (congrArg Units.val he))

variable {n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (hr : r ≠ 0)

local notation "G" => (D.cocycle.Extension ⧸ kpSplitCentreLift D)
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "P" => kpSplitCentreQuotientProjection D hr
local notation "p" => kpNumberFieldAdelicProjection D

include hσ in
theorem kpTrace_linear_center_reduction :
    ∃ B : Set H, IsCompact B ∧ ∀ z ∈ Subgroup.center H,
      ∃ a ∈ Γ, P a ∈ Subgroup.center H ∧ P a * z ∈ B := by
  obtain ⟨C, hC, hc, hrep⟩ := NormOneIdeleClass.exists_isCompact_fundamentalSet K
  refine ⟨kpTraceNormalizedScalar K hr '' C, hC.image (kpTraceNormalizedScalar K hr).continuous, ?_⟩
  intro z hz
  obtain ⟨x, hx, ex⟩ := kpTrace_normOne_center_scalar hr z hz
  obtain ⟨a, ha⟩ := hrep x hx
  let b := q (σ (scalar a))
  have he : (P b).val = AdelicGL.scalar K r (Global.diagonalUnits K a) := by
    unfold b
    rw [kpSplitCentreQuotientProjection_rational D σ hσ hr]
    exact rational_diagonalMatrixUnits (fun _ => a)
  refine ⟨b, ⟨_, ⟨scalar a, rfl⟩, rfl⟩, ?_, _, ha, ?_⟩
  · apply Subgroup.mem_center_iff.mpr
    intro y
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, he]
    exact (AdelicGL.scalar_commute K r _ _).symm.eq
  · apply Subtype.ext
    rw [kpTraceNormalizedScalar_val hr _ (hc ha), map_mul, ex, Subgroup.coe_mul, he]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  [Finite A] (hA : ∀ a : A, a ^ n = 1)

include hOpen hπ hA in
theorem kpTraceProjection_finite_ker : ((P).ker : Set G).Finite := by
  obtain ⟨s, _, hs, hsZ⟩ := exists_kpSplitCentreLift_eq_range D hOpen hπ hr hA
  refine (Set.finite_range (q ∘ inl D.cocycle)).subset ?_
  intro z hz
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) z
  have hx : p x ∈ AdelicGL.splitCentre K r :=
    (normalize_eq_one_iff hr _).mp (MonoidHom.mem_ker.mp hz)
  let t := determinantNorm K r (p x)
  have he : p ((s t)⁻¹ * x) = 1 := by
    rw [map_mul, map_inv, hs, show scalarSection t = p x from
      (mem_splitCentre_iff_scalarSection hr _).mp hx, inv_mul_cancel]
  have hq : q (s t) = 1 := (QuotientGroup.eq_one_iff _).mpr (by rw [hsZ]; exact ⟨t, rfl⟩)
  refine ⟨((s t)⁻¹ * x).left, ?_⟩
  rw [Function.comp_apply, ← (kpNumberFieldAdelicProjection_eq_one_iff D _).mp he,
    map_mul, map_inv, hq, inv_one, one_mul]

set_option maxHeartbeats 800000 in
include hσ hr hOpen hπ hA in
theorem kpTrace_split_center_compact (ν : Measure (KPAutomorphicQuotient D σ))
    (hν : IsKPQuotientRightInvariant D σ ν) (hn : ν ≠ 0) [IsFiniteMeasure ν] :
    letI := D.adelicTopology
    ∃ L : Set G, IsCompact L ∧ ∀ z ∈ Subgroup.center G,
      ∃ a ∈ Γ, a ∈ Subgroup.center G ∧ a * z ∈ L := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let := kpSplitCentreQuotient_t2Space D hOpen hπ hr hA
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc D hOpen hπ
  let := kpSplitCentreRational_discreteTopology D σ hσ hOpen hπ hr
  let : MeasurableSpace (LeftQuotient Γ) := borel _
  let : BorelSpace (LeftQuotient Γ) := ⟨rfl⟩
  let : BorelSpace (KPAutomorphicQuotient D σ) := ⟨rfl⟩
  let := leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
  let e := (kpSplitCentreAutomorphicHomeomorph D σ hOpen).toMeasurableEquiv
  have hn' := (Measure.map_eq_zero_iff e.measurable.aemeasurable).not.mpr hn
  have hq (a b : G) (h : LeftCosetSpace.mk Γ a = LeftCosetSpace.mk Γ b) :
      ∃ γ ∈ Γ, a = γ * b :=
    ⟨_, (LeftCosetSpace.mk_eq_mk_iff Γ b a).mp h.symm, (inv_mul_cancel_right _ _).symm⟩
  have hi (g : G) : MeasurePreserving (rightTranslate Γ g) (ν.map e) (ν.map e) := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) g
    have he : rightTranslate Γ (q x) ∘ e = e ∘ LeftCosetSpace.rightTranslate (kpAutomorphicSubgroup D σ) x := by
      funext a
      obtain ⟨y, rfl⟩ := LeftCosetSpace.mk_surjective (kpAutomorphicSubgroup D σ) a
      change LeftCosetSpace.mk Γ (q y * q x) = LeftCosetSpace.mk Γ (q (y * x))
      rw [map_mul]
    refine ⟨(rightTranslate Γ (q x)).measurable, ?_⟩
    rw [Measure.map_map (rightTranslate Γ (q x)).measurable e.measurable, he,
      ← Measure.map_map e.measurable (hν x).measurable, (hν x).map_eq]
  obtain ⟨T, ht⟩ := exists_kpTraceCentralTest Γ _ (LeftCosetSpace.continuous_mk Γ)
    (LeftCosetSpace.mk_surjective Γ) hq (ν.map e) hn' (fun g => ⟨_, hi g, fun _ => rfl⟩)
  obtain ⟨B, hb, hrep⟩ := kpTrace_linear_center_reduction D σ hσ hr
  exact kpTrace_compact_center_of_projection Γ P
    (isProperMap_kpSplitCentreQuotientProjection D hOpen hπ hr hA)
    (kpSplitCentreQuotientProjection_isOpenQuotientMap D hOpen hπ hr).surjective
    (kpTraceProjection_finite_ker D hr hOpen hπ hA) (kpTraceProjection_injOn D σ hσ hr) ht hb hrep

end Langlands.KazhdanPatterson
