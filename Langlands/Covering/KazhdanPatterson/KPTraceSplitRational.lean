import Langlands.Covering.KazhdanPatterson.KPTraceSplitCenterCompact

/-! # Rational embeddings and central characters after dividing by positive scalars -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (scalar)
open MeasureTheory NumberField AdelicBlockDeterminantCharacter
open scoped commutatorElement
attribute [local instance] trivialCoefficientAction

open private scalarSection determinantNorm_scalarSection from
  Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r

/-- The diagonal embedding into determinant norm one. -/
def kpTraceNormOneEmbedding (K : Type) [Field K] [NumberField K] (r : ℕ) :
    RationalGL K r →* AdelicGL.determinantNormOne K r :=
  (AdelicGL.rational K r).codRestrict _ (determinantNorm_rational K r)

/-- Determinant of a norm-one adelic matrix as an idele. -/
def kpTraceNormOneDet (K : Type) [Field K] [NumberField K] (r : ℕ) :
    AdelicGL.determinantNormOne K r →* Ideles K :=
  (AdelicGL.determinant K r).toMonoidHom.comp (AdelicGL.determinantNormOne K r).subtype

local notation "R" => kpTraceNormOneEmbedding K r

theorem kpTraceNormOneEmbedding_injective : Function.Injective (kpTraceNormOneEmbedding K r) :=
  fun _ _ h => AdelicGL.rational_injective K r (congrArg Subtype.val h)

theorem kpTraceNormOneEmbedding_range : (R).range = Δ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

theorem kpTraceNormOneEmbedding_scalar (a : Kˣ) :
    (R (scalar a)).val = AdelicGL.scalar K r (diagonalUnits K a) :=
  rational_diagonalMatrixUnits (fun _ => a)

theorem kpTraceNormOneEmbedding_center (a : Kˣ) : R (scalar a) ∈ Subgroup.center H := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, kpTraceNormOneEmbedding_scalar]
  exact (AdelicGL.scalar_commute K r _ _).symm.eq

theorem kpTraceNormOneDet_continuous : Continuous (kpTraceNormOneDet K r) :=
  (AdelicGL.determinant K r).continuous.comp continuous_subtype_val

theorem kpTraceNormOneDet_scalar (a : Kˣ) :
    kpTraceNormOneDet K r (R (scalar a)) = diagonalUnits K (a ^ r) := by
  change Matrix.GeneralLinearGroup.det (R (scalar a)).val = _
  rw [kpTraceNormOneEmbedding_scalar, map_pow]
  change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin r) (diagonalUnits K a)) = _
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]

theorem kpTraceNormOneEmbedding_compact (hr : r ≠ 0) :
    ∃ B : Set H, IsCompact B ∧ ∀ z ∈ Subgroup.center H,
      ∃ a ∈ Δ, a ∈ Subgroup.center H ∧ a * z ∈ B := by
  obtain ⟨C, hC, hc, hrep⟩ := NormOneIdeleClass.exists_isCompact_fundamentalSet K
  refine ⟨kpTraceNormalizedScalar K hr '' C, hC.image (kpTraceNormalizedScalar K hr).continuous, ?_⟩
  intro z hz
  obtain ⟨x, hx, ex⟩ := kpTrace_normOne_center_scalar hr z hz
  obtain ⟨a, ha⟩ := hrep x hx
  refine ⟨R (scalar a), ⟨scalar a, rfl⟩, kpTraceNormOneEmbedding_center a, _, ha, ?_⟩
  apply Subtype.ext
  rw [kpTraceNormalizedScalar_val hr _ (hc ha), map_mul, ex, Subgroup.coe_mul,
    kpTraceNormOneEmbedding_scalar]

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

include hσ hr in
theorem kpTraceSplitEmbedding_injective : Function.Injective ((q).comp σ) := by
  intro x y he
  apply AdelicGL.rational_injective K r
  rw [← kpSplitCentreQuotientProjection_rational D σ hσ hr,
    ← kpSplitCentreQuotientProjection_rational D σ hσ hr]
  exact congrArg (fun z : G => (P z).val) he

theorem kpTraceSplitEmbedding_range : ((q).comp σ).range = Γ := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩

include hσ in
theorem kpTraceSplitDet_scalar (a : Kˣ) :
    ((kpTraceNormOneDet K r).comp P) (q (σ (scalar a))) = diagonalUnits K (a ^ r) := by
  have he : P (q (σ (scalar a))) = R (scalar a) :=
    Subtype.ext (kpSplitCentreQuotientProjection_rational D σ hσ hr _)
  rw [MonoidHom.comp_apply, he, kpTraceNormOneDet_scalar]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  [Finite A] (hA : ∀ a : A, a ^ n = 1)

include hr hOpen hπ hA in
theorem kpTraceSplit_center_iff (z : D.cocycle.Extension) :
    q z ∈ Subgroup.center G ↔ z ∈ Subgroup.center D.cocycle.Extension := by
  constructor
  · intro hz
    obtain ⟨s, _, hs, hsZ⟩ := exists_kpSplitCentreLift_eq_range D hOpen hπ hr hA
    apply Subgroup.mem_center_iff.mpr
    intro x
    have he : ⁅x, z⁆ ∈ kpSplitCentreLift D := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q ⁅x, z⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, Subgroup.mem_center_iff.mp hz]
    rw [hsZ] at he
    obtain ⟨t, ht⟩ := he
    have hu : t = 1 := by
      rw [← determinantNorm_scalarSection (K := K) hr t, ← hs, ht, map_commutatorElement,
        map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
    rw [hu, map_one] at ht
    exact commutatorElement_eq_one_iff_mul_comm.mp ht.symm
  · intro hz
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz]

open _root_.Topology

private theorem center_quotient {U V : Type*} [Group U] [Group V] [TopologicalSpace U]
    [TopologicalSpace V] (f : U →* V) (hf : IsOpenQuotientMap f)
    (hc : ∀ x, f x ∈ Subgroup.center V ↔ x ∈ Subgroup.center U) :
    ∃ j : Subgroup.center U →* Subgroup.center V, IsOpenQuotientMap j ∧ ∀ z, (j z).val = f z.val := by
  let j := (f.comp (Subgroup.center U).subtype).codRestrict (Subgroup.center V)
    (fun z => (hc _).mpr z.property)
  refine ⟨j, ⟨?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro y
    obtain ⟨x, hx⟩ := hf.surjective y.val
    exact ⟨⟨x, (hc x).mp (hx.symm ▸ y.property)⟩, Subtype.ext hx⟩
  · exact (hf.continuous.comp continuous_subtype_val).subtype_mk _
  · intro S hs
    obtain ⟨B, hb, rfl⟩ := isOpen_induced_iff.mp hs
    have he : j '' (Subtype.val ⁻¹' B) = (Subtype.val : Subgroup.center V → V) ⁻¹' (f '' B) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, hx, rfl⟩
      · rintro ⟨x, hx, hy⟩
        exact ⟨⟨x, (hc x).mp (hy.symm ▸ y.property)⟩, hx, Subtype.ext hy⟩
    rw [he]
    exact (hf.isOpenMap _ hb).preimage continuous_subtype_val

include hr hOpen hπ hA in
/-- A continuous automorphic central character descends to the split quotient,
with the same values on every lifted central element. -/
theorem kpTraceSplit_character (η : Subgroup.center D.cocycle.Extension →* ℂˣ)
    (ht : ∀ z : Subgroup.center D.cocycle.Extension, z.val ∈ kpAutomorphicSubgroup D σ → η z = 1) :
    letI := D.adelicTopology
    Continuous η → ∃ ω : Subgroup.center G →* ℂˣ, Continuous ω ∧
      (∀ z : Subgroup.center G, z.val ∈ Γ → ω z = 1) ∧
      ∀ (z : Subgroup.center D.cocycle.Extension) (y : Subgroup.center G),
        q z.val = y.val → ω y = η z := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  intro hη
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  obtain ⟨j, hj, hjq⟩ := center_quotient q hq (kpTraceSplit_center_iff D hr hOpen hπ hA)
  have he : (Γ).comap q = kpAutomorphicSubgroup D σ := by
    rw [kpSplitCentreRationalSubgroup, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
      sup_comm, kpAutomorphicSubgroup]
  have hker : j.ker ≤ η.ker := by
    intro z hz
    apply ht
    rw [← he, Subgroup.mem_comap, ← hjq, MonoidHom.mem_ker.mp hz]
    exact (Γ).one_mem
  let ω := j.liftOfSurjective hj.surjective ⟨η, hker⟩
  have hω (z) : ω (j z) = η z := by simp [ω, MonoidHom.liftOfSurjective]
  refine ⟨ω, hj.continuous_comp_iff.mp ?_, ?_, ?_⟩
  · rwa [show ω ∘ j = η from funext hω]
  · intro y hy
    obtain ⟨z, rfl⟩ := hj.surjective y
    rw [hω]
    apply ht
    rwa [← he, Subgroup.mem_comap, ← hjq]
  · intro z y hy
    rw [← show j z = y from Subtype.ext ((hjq z).trans hy), hω]

end Langlands.KazhdanPatterson
