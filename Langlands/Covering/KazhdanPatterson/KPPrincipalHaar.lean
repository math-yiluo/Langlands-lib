import Langlands.Covering.KazhdanPatterson.KPUniformPrincipalBound
import Langlands.Group.GL.LocalFieldTopology
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Additive coordinates for probability Haar on deep principal subgroups -/

noncomputable section

namespace Langlands.KazhdanPatterson.PrincipalLayer

open MeasureTheory MeasureTheory.Measure ValuativeRel Conductor Matrix
open scoped ENNReal

private theorem map_left_unit {A : Type} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
    [CompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
    (ν : Measure A) [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] (a : Aˣ) :
    ν.map (fun x => a.val * x) = ν := by
  let f : A →+ A := AddMonoidHom.mulLeft a.val
  have hf : Continuous f := continuous_const.mul continuous_id
  have hs : Function.Surjective f := fun y => ⟨(a⁻¹).val * y, by
    change a.val * ((a⁻¹).val * y) = y
    rw [← mul_assoc, Units.mul_inv, one_mul]⟩
  have : (ν.map f).IsAddHaarMeasure := Measure.isAddHaarMeasure_map ν f hf hs
    ((isProperMap_iff_tendsto_cocompact.mp hf.isProperMap).2)
  have : IsProbabilityMeasure (ν.map f) := inferInstance
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (ν.map f) ν

private theorem restrict_eq_map {G X : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure X) [IsProbabilityMeasure ν] (f : X → G) (hf : Measurable f)
    (hmem : ∀ x, f x ∈ K) (hact : ∀ g ∈ K, ∃ t : X → X, Measurable t ∧ ν.map t = ν ∧
      ∀ x, f (t x) = g * f x) :
    μ.restrict K = μ K • ν.map f := by
  have : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup K.toSubgroup)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let i : K → G := Subtype.val
  let p : X → K := fun x => ⟨f x,hmem x⟩
  have hp : Measurable p := hf.subtype_mk
  let κ := μ.comap i
  have : κ.IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance)
    (f := K.toSubgroup.subtype) μ K.isOpen.isOpenEmbedding_subtypeVal
  have : IsProbabilityMeasure (ν.map p) := inferInstance
  have : (ν.map p).IsMulLeftInvariant := by
    constructor
    intro g
    obtain ⟨t,ht,he,hg⟩ := hact g g.property
    rw [Measure.map_map (show Measurable (fun x => g * x) from (continuous_const.mul continuous_id).measurable) hp,
      show (fun x => g * x) ∘ p = p ∘ t from funext fun x => Subtype.ext (hg x).symm,
      ← Measure.map_map hp ht, he]
  have : (ν.map p).IsHaarMeasure :=
    isHaarMeasure_of_isCompact_nonempty_interior _ Set.univ isCompact_univ (by simp) (by simp) (by simp)
  have e := isMulInvariant_eq_smul_of_compactSpace κ (ν.map p)
  have ei : κ.map i = μ.restrict K := map_comap_subtype_coe K.isOpen.measurableSet μ
  have e' := congrArg (Measure.map i) e
  change κ.map i = Measure.map i (_ • ν.map p) at e'
  rw [ei, Measure.map_smul, Measure.map_map measurable_subtype_coe hp] at e'
  have hc := congrArg (fun m : Measure G => m Set.univ) e'
  simp only [restrict_apply_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    Measure.map_apply (measurable_subtype_coe.comp hp) MeasurableSet.univ, Set.preimage_univ,
    measure_univ, mul_one] at hc
  rw [hc, ← ENNReal.smul_def]
  exact e'
  exact measurable_subtype_coe.aemeasurable

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r : ℕ} {u : 𝒪[F]} {m : ℕ}
local notation "M" => Matrix (Fin (r+1)) (Fin (r+1)) 𝒪[F]
local notation "G" => GeneralLinearGroup (Fin (r+1)) F
local notation "K" => principalLevelOpenSubgroup F r m

/-- The matrix chart with parameter `u^m` for the principal subgroup of level `m`. -/
def chart (hu : Irreducible u) (hm : 0 < m) (X : M) : G :=
  GeneralLinearGroup.map 𝒪[F].subtype (level_unit
    (fun h => hu.not_isUnit ((isUnit_pow_iff hm.ne').mp h)) X).unit

theorem chart_mem (hu : Irreducible u) (hm : 0 < m) (X : M) : chart hu hm X ∈ K := by
  change chart hu hm X ∈ principalLevelSubgroup F r m
  rw [principal_eq hu]
  exact ⟨_,mem_level.mpr ⟨X,rfl⟩,rfl⟩

theorem chart_val (hu : Irreducible u) (hm : 0 < m) (X : M) :
    (chart hu hm X).val = 1 + (u : F)^m • (𝒪[F].subtype.mapMatrix X) := by
  change 𝒪[F].subtype.mapMatrix (1 + u ^ m • X) = _
  rw [map_add, map_one]
  congr 1

theorem continuous_chart (hu : Irreducible u) (hm : 0 < m) :
    Continuous (chart (r := r) hu hm) := by
  have := LocalFieldTopology.t2Space F
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_principalLevelOpenSubgroup F r m)
  let p : M → K := fun X => ⟨chart hu hm X, chart_mem hu hm X⟩
  let i : K → Matrix (Fin (r+1)) (Fin (r+1)) F := fun g => g.val.val
  have hi : Continuous i := Units.continuous_val.comp continuous_subtype_val
  have he := hi.isClosedEmbedding (show Function.Injective i from
    fun _ _ h => Subtype.ext (Units.ext h))
  suffices Continuous p from continuous_subtype_val.comp this
  apply he.isEmbedding.continuous_iff.mpr
  change Continuous (fun X : M => (chart hu hm X).val)
  simp_rw [chart_val]
  apply continuous_const.add
  refine continuous_matrix fun i j => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply_apply i j))

/-- The probability Haar measure in integral matrix coordinates pushes forward to
probability Haar on the principal subgroup at every positive level. -/
def PrincipalHaarStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r : ℕ) {u : 𝒪[F]} (hu : Irreducible u) {m : ℕ} (hm : 0 < m)
    [MeasurableSpace (GeneralLinearGroup (Fin (r+1)) F)]
    [BorelSpace (GeneralLinearGroup (Fin (r+1)) F)]
    (μ : Measure (GeneralLinearGroup (Fin (r+1)) F)) [μ.IsHaarMeasure]
    [MeasurableSpace (Matrix (Fin (r+1)) (Fin (r+1)) 𝒪[F])]
    [BorelSpace (Matrix (Fin (r+1)) (Fin (r+1)) 𝒪[F])]
    (ν : Measure (Matrix (Fin (r+1)) (Fin (r+1)) 𝒪[F]))
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν],
    μ.restrict (principalLevelOpenSubgroup F r m) =
      μ (principalLevelOpenSubgroup F r m) • ν.map (chart hu hm)

theorem principalHaar : PrincipalHaarStatement := by
  intro F _ _ _ _ r u hu m hm _ _ μ _ _ _ ν _ _
  have := LocalFieldTopology.t2Space F
  have : CompactSpace (Matrix (Fin (r+1)) (Fin (r+1)) 𝒪[F]) :=
    inferInstanceAs (CompactSpace (Fin (r+1) → Fin (r+1) → 𝒪[F]))
  refine restrict_eq_map _ (isCompact_principalLevelOpenSubgroup F r m) μ ν _
    (continuous_chart hu hm).measurable (chart_mem hu hm) ?_
  intro g hg
  change g ∈ principalLevelSubgroup F r m at hg
  rw [principal_eq hu] at hg
  obtain ⟨a,ha,rfl⟩ := hg
  obtain ⟨Y,hY⟩ := mem_level.mp ha
  refine ⟨(fun x => Y + a.val * x), (continuous_const.add (continuous_const.mul continuous_id)).measurable, ?_, ?_⟩
  · rw [show (fun x => Y + a.val * x) = (fun x => Y + x) ∘ (fun x => a.val * x) from rfl,
      ← Measure.map_map (show Measurable (fun x => Y + x) from (continuous_const.add continuous_id).measurable)
        (show Measurable (fun x => a.val * x) from (continuous_const.mul continuous_id).measurable), map_left_unit ν a, map_add_left_eq_self]
  · intro X
    unfold chart
    rw [← map_mul]
    apply congrArg
    apply Units.ext
    change 1 + u ^ m • (Y + a.val * X) = a.val * (1 + u ^ m • X)
    rw [smul_add, ← add_assoc, ← hY, mul_add, mul_one, Matrix.mul_smul]

end Langlands.KazhdanPatterson.PrincipalLayer
