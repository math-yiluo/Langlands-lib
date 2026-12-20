import Langlands.Covering.KazhdanPatterson.KPTraceRealTriangularLift

/-! # Haar integration in lifted triangular coordinates -/

noncomputable section
set_option maxHeartbeats 500000
namespace Langlands.KazhdanPatterson.RealTriangularLift
open Langlands.GeneralLinear Langlands.Global.RankinSelbergGlobal.RealIwasawa
open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal

variable {m : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
local notation "A" => (Fin m → ℝ)
local notation "N" => (upperUnipotent m ℝ)
local notation "P" => ((A) × N)
variable (D : RealTriangularLift m G)

/-- The copy of the positive triangular subgroup given by the chosen lift. -/
def triangular : Subgroup G where
  carrier := Set.range D.lift
  one_mem' := ⟨(0,1), D.lift_one⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨shift x y, (D.lift_mul x y).symm⟩
  inv_mem' := by
    rintro _ ⟨⟨t,u⟩, rfl⟩
    have he := D.inv_mul_lift 0 t 1 u
    rw [D.lift_one, mul_one] at he
    exact ⟨_, he.symm⟩

theorem isClosed_triangular [T2Space G] : IsClosed (D.triangular : Set G) :=
  D.isClosedEmbedding_lift.isClosed_range

/-- Parametrization of the triangular subgroup by logarithms and unipotent entries. -/
def triangularHomeomorph : P ≃ₜ D.triangular where
  toFun x := ⟨D.lift x, x, rfl⟩
  invFun g := coordinates (D.proj g.val)
  left_inv := D.coordinates_lift
  right_inv := by
    rintro ⟨_,x,rfl⟩
    exact Subtype.ext (congrArg D.lift (D.coordinates_lift x))
  continuous_toFun := D.continuous_lift.subtype_mk _
  continuous_invFun := continuous_coordinates.comp (D.continuous_proj.comp continuous_subtype_val)

variable [IsTopologicalGroup G] {L : Type*} [Group L] [TopologicalSpace L]

/-- Iwasawa multiplication for a given compact homomorphism. -/
def chart (j : L →* G) (x : P × L) := D.lift x.1 * j x.2

theorem continuous_chart {j : L →* G} (hj : Continuous j) : Continuous (D.chart j) :=
  (D.continuous_lift.comp continuous_fst).mul (hj.comp continuous_snd)

variable [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (upperUnipotent m ℝ)] [BorelSpace (upperUnipotent m ℝ)]
  (ν : Measure (upperUnipotent m ℝ)) [ν.IsHaarMeasure] [SigmaFinite ν]

private instance : SecondCountableTopology N :=
  (upperEntryCoordinates m (K := ℝ)).secondCountableTopology

theorem triangular_isHaarMeasure :
    ((volume.prod ν).map D.triangularHomeomorph).IsHaarMeasure := by
  let e := D.triangularHomeomorph
  let σ := (volume.prod ν).map e
  have : IsFiniteMeasureOnCompacts σ := IsFiniteMeasureOnCompacts.map _ e
  have : IsOpenPosMeasure σ := e.continuous.isOpenPosMeasure_map e.surjective
  refine { map_mul_left_eq_self := fun p => ?_ }
  let q := e.symm p
  have he : (p * ·) ∘ e = e ∘ shift q := by
    funext x
    apply Subtype.ext
    change p.val * D.lift x = D.lift (shift q x)
    have hq : D.lift q = p.val := congrArg Subtype.val (e.apply_symm_apply p)
    rw [← hq, D.lift_mul]
    rfl
  have hp : MeasurePreserving (shift q) (volume.prod ν) (volume.prod ν) :=
    (measurePreserving_add_left volume q.1).skew_product (continuous_shift q).snd.measurable
      (Filter.Eventually.of_forall fun y => map_mul_left_eq_self ν (conjTorus (-y) q.2))
  change Measure.map (p * ·) σ = σ
  rw [show σ = (volume.prod ν).map e from rfl, Measure.map_map (measurable_const_mul _) e.measurable,
    he, ← Measure.map_map e.measurable hp.measurable, hp.map_eq]

variable [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [IsTopologicalGroup L] [CompactSpace L] [MeasurableSpace L] [BorelSpace L]

theorem exists_haar_chart (μ : Measure G) [μ.IsHaarMeasure] (κ : Measure L) [κ.IsHaarMeasure]
    (j : L →* G) (hj : Continuous j) (h : ∀ g : G, ∃ x k, g = D.lift x * j k) :
    ∃ c : ℝ≥0, 0 < c ∧ μ = c • (((volume.prod ν).prod κ).map (D.chart j)) := by
  let e := D.triangularHomeomorph
  let σ := (volume.prod ν).map e
  have : σ.IsHaarMeasure := D.triangular_isHaarMeasure ν
  let i := j.rangeRestrict
  have hi : Continuous i := hj.subtype_mk _
  have : (κ.map i).IsHaarMeasure := isHaarMeasure_map_of_isFiniteMeasure κ i hi
    j.rangeRestrict_surjective
  have hf (g : G) : ∃ x ∈ D.triangular, ∃ k ∈ j.range, g = x * k := by
    obtain ⟨x,k,hg⟩ := h g
    exact ⟨_, ⟨x, rfl⟩, _, ⟨k, rfl⟩, hg⟩
  obtain ⟨c,hc,he⟩ := Langlands.CompactFactorization.exists_pos_eq_smul_map_mul_prod
    μ D.triangular D.isClosed_triangular j.range (isCompact_range hj) hf σ (κ.map i)
  refine ⟨c, hc, ?_⟩
  have hm : Measurable (fun p : D.triangular × j.range => p.1.val * p.2.val) :=
    (measurable_subtype_coe.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)
  rw [he, show σ = (volume.prod ν).map e from rfl,
    Measure.map_prod_map _ _ e.measurable hi.measurable,
    Measure.map_map hm (e.measurable.prodMap hi.measurable)]
  rfl

/-- Iwasawa integration restricted to an open subgroup, with ambient Haar measure. -/
theorem exists_haar_chart_restrict (μ : Measure G) [μ.IsHaarMeasure] (κ : Measure L)
    [κ.IsHaarMeasure] (j : L →* G) (hj : Continuous j) (H : Subgroup G)
    (ho : IsOpen (H : Set G)) (hl : ∀ x, D.lift x ∈ H) (hk : ∀ k, j k ∈ H)
    (h : ∀ g ∈ H, ∃ x k, g = D.lift x * j k) :
    ∃ c : ℝ≥0, 0 < c ∧ μ.restrict (H : Set G) =
      c • (((volume.prod ν).prod κ).map (D.chart j)) := by
  let D' : RealTriangularLift m H :=
    { proj := D.proj.comp H.subtype
      continuous_proj := D.continuous_proj.comp continuous_subtype_val
      lift := fun x => ⟨D.lift x, hl x⟩
      continuous_lift := D.continuous_lift.subtype_mk _
      lift_one := Subtype.ext D.lift_one
      proj_lift := D.proj_lift
      lift_mul := fun x y => Subtype.ext (D.lift_mul x y) }
  let i := j.codRestrict H hk
  have hi : Continuous i := hj.subtype_mk _
  have hf (g : H) : ∃ x k, g = D'.lift x * i k := by
    obtain ⟨x,k,hg⟩ := h g g.2
    exact ⟨x,k,Subtype.ext hg⟩
  have : LocallyCompactSpace H := ho.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set G))
  have : (μ.comap H.subtype).IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) μ
    (f := H.subtype) ho.isOpenEmbedding_subtypeVal
  obtain ⟨c,hc,he⟩ := D'.exists_haar_chart ν (μ.comap H.subtype) κ i hi hf
  refine ⟨c, hc, ?_⟩
  rw [← map_comap_subtype_coe ho.measurableSet]
  change (μ.comap H.subtype).map H.subtype = _
  have hm : Measurable H.subtype := measurable_subtype_coe
  rw [he, Measure.map_smul, Measure.map_map hm (D'.continuous_chart hi).measurable]
  · rfl
  · exact hm.aemeasurable

end Langlands.KazhdanPatterson.RealTriangularLift
