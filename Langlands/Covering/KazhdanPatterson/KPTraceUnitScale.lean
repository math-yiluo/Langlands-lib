import Langlands.Covering.KazhdanPatterson.KPTraceSphericalUnit
import Langlands.Covering.KazhdanPatterson.KPEllipticComparisonPair
import Langlands.Covering.KazhdanPatterson.KPTraceTensorTopology

/-! # Haar normalizations for the two unit averages -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global KTheory
open NormalizedTwoCocycle.Extension (inl inl_mul_sectionMap sectionMap projection projection_surjective)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction

section Scale
variable {Y : Type} [Group Y] [MeasurableSpace (Subgroup.center Y)]
    (μ : Measure (Subgroup.center Y)) (W : Subgroup Y)

/-- Reciprocal central volume of a subgroup, used for a compact open support subgroup. -/
def kpTraceUnitScale : ℝ≥0 := (μ {z : Subgroup.center Y | z.val ∈ W}).toNNReal⁻¹

variable [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
    [BorelSpace (Subgroup.center Y)] [μ.IsHaarMeasure]

private theorem unit_volume (ho : IsOpen (W : Set Y)) (hc : IsCompact (W : Set Y))
    (ω : Subgroup.center Y →* ℂˣ) (f : Y → ℂ)
    (hf : ∀ z : Subgroup.center Y, f z.val * (ω z : ℂ) = if z.val ∈ W then 1 else 0) :
    0 < kpTraceUnitScale μ W ∧
    centerAverage (kpTraceUnitScale μ W • μ) ω f 1 = 1 ∧
    (centerAverage μ ω f 1 = 1 → kpTraceUnitScale μ W = 1) := by
  let S := {z : Subgroup.center Y | z.val ∈ W}
  have hZ : IsClosed (Subgroup.center Y : Set Y) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hS : IsCompact S := hZ.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  have hO : IsOpen S := ho.preimage continuous_subtype_val
  have hp : 0 < μ.real S := ENNReal.toReal_pos (hO.measure_pos μ ⟨1,W.one_mem⟩).ne' hS.measure_ne_top
  have hv : centerAverage μ ω f 1 = (μ.real S : ℂ) := by
    have he (z : Subgroup.center Y) : f (z.val * 1) * (ω z : ℂ) = S.indicator (fun _ => (1 : ℂ)) z := by
      rw [mul_one,hf]
      simp only [Set.indicator,S,Set.mem_ofPred_eq]
    unfold centerAverage
    simp_rw [he]
    rw [integral_indicator_const _ hO.measurableSet, Complex.real_smul, mul_one]
  have hscale : (kpTraceUnitScale μ W : ℝ) = (μ.real S)⁻¹ := by
    rw [kpTraceUnitScale, NNReal.coe_inv]
    rfl
  refine ⟨NNReal.coe_pos.mp (hscale.symm ▸ inv_pos.mpr hp),?_,?_⟩
  · rw [← kpTrace_centerAverage_rescale]
    have he : ∀ a : ℂ, centerAverage μ ω (a • f) 1 = a * centerAverage μ ω f 1 := by
      intro a
      simp only [centerAverage, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    rw [he, hv, hscale, Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
  · intro h
    rw [hv, Complex.ofReal_eq_one] at h
    exact NNReal.eq (by rw [hscale,h,inv_one,NNReal.coe_one])

end Scale

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin r) (O w)
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)

theorem kpTraceLinearTailUnit_scale (w : V) [T2Space ((L) w)]
    [MeasurableSpace (Subgroup.center ((L) w))] [BorelSpace (Subgroup.center ((L) w))]
    (μ : Measure (Subgroup.center ((L) w))) [μ.IsHaarMeasure] (ω : Subgroup.center ((L) w) →* ℂˣ)
    (ho : IsOpen ((I) w : Set ((L) w))) (hc : IsCompact ((I) w : Set ((L) w)))
    (hω : ∀ z : Subgroup.center ((L) w), z.val ∈ (I) w → ω z = 1) :
    let a := kpTraceUnitScale μ ((I) w)
    0 < a ∧ centerAverage (a • μ) ω (kpTraceLinearTailUnit w) 1 = 1 ∧
      (centerAverage μ ω (kpTraceLinearTailUnit w) 1 = 1 → a = 1) := by
  apply unit_volume μ _ ho hc
  intro z
  unfold kpTraceLinearTailUnit
  split_ifs with h
  · rw [hω z h, Units.val_one, one_mul]
  · exact zero_mul _

variable {n : ℕ} {A : Type} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
local notation "E" => fun w => NormalizedTwoCocycle.Extension (D.localCocycle w)

theorem kpTraceTailUnit_scale (ε : A →* ℂˣ) (w : V)
    (hw : w ∈ kpNumberFieldTamePlaces (K := K) n)
    [TopologicalSpace (E w)] [IsTopologicalGroup (E w)] [T2Space (E w)]
    [MeasurableSpace (Subgroup.center (E w))] [BorelSpace (Subgroup.center (E w))]
    (μ : Measure (Subgroup.center (E w))) [μ.IsHaarMeasure] (ω : Subgroup.center (E w) →* ℂˣ)
    (hp : IsLocalHomeomorph (projection (D.localCocycle w)))
    (ho : IsOpen ((I) w : Set ((L) w))) (hc : IsCompact ((I) w : Set ((L) w)))
    (hε : ∀ a, ω ⟨inl (D.localCocycle w) a, (D.localCocycle w).inl_mem_center a⟩ = ε a)
    (hω : ∀ z : Subgroup.center (E w), z.val ∈ D.liftedLevel w → ω z = 1) :
    let a := kpTraceUnitScale μ (((I) w).comap (projection (D.localCocycle w)))
    0 < a ∧ centerAverage (a • μ) ω (kpTraceTailUnit D ε w) 1 = 1 ∧
      (centerAverage μ ω (kpTraceTailUnit D ε w) 1 = 1 → a = 1) := by
  have hpr : IsProperMap (projection (D.localCocycle w)) := by
    apply Global.isProperMap_groupHom_of_finiteKernel hp.continuous hp.isOpenMap (projection_surjective _)
    rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection]
    exact Set.finite_range _
  apply unit_volume μ _ (ho.preimage hp.continuous) (hpr.isCompact_preimage hc)
  intro z
  change kpTraceTailUnit D ε w z.val * _ = if z.val.right ∈ (I) w then 1 else 0
  unfold kpTraceTailUnit
  split_ifs with h
  · let a : Subgroup.center (E w) := ⟨inl (D.localCocycle w) z.val.left,
      (D.localCocycle w).inl_mem_center _⟩
    have he : (a⁻¹ * z).val = sectionMap (D.localCocycle w) z.val.right :=
      inv_mul_eq_iff_eq_mul.mpr (inl_mul_sectionMap _ z.val).symm
    have hm : (a⁻¹ * z).val ∈ D.liftedLevel w := by
      rw [he, D.mem_liftedLevel_iff, adelicTameLinearLevel, ite_eq_left hw]
      exact ⟨rfl,h⟩
    have hz := hω _ hm
    rw [map_mul,map_inv,inv_mul_eq_one] at hz
    rw [← hz, show ω a = ε z.val.left from hε _, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  · exact zero_mul _

end Langlands.KazhdanPatterson
