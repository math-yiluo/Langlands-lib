import Langlands.Covering.KazhdanPatterson.KPArchFullAverage

/-! # Shear cancellation after full compact averaging -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open scoped Classical
namespace Langlands.KazhdanPatterson.KPArchRadial
open NumberField Global Global.ArchimedeanGL TraceFormula.ArchimedeanUnitary
open _root_.MeasureTheory Set Function
open private pairLaw msPair bsPair from Langlands.Covering.KazhdanPatterson.KPArchFullAverage
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
local notation "Test" => SmoothCompactKernel K 2
local notation "G" => InfiniteAdelicGL K 2
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
local notation "H" => standardInfiniteCompact K 2
local notation "X" => (H × H)
local notation "p" => KPArchFactors.p (factors P)
local notation "q" => KPArchFactors.q (factors P)

private theorem first_unitary (k : H) : ∃ a : U, p k.val = compact P a := by
  let g := readPlace P (archimedeanGLCoordinates K 2 k.val)
  have hg : g.val ∈ U := by
    have hm := (mem_standardInfiniteCompact_iff K 2 k.val).mp k.property
    cases P with
    | ofIsReal h => exact hm.1 ⟨_, h⟩
    | ofIsComplex h => exact hm.2 ⟨_, h⟩
  let a : U := ⟨g.val, hg⟩
  have ha : g = Unitary.toUnits a := Units.ext rfl
  refine ⟨a, ?_⟩
  change (archimedeanGLCoordinates K 2).symm (P.mixedInclusion 2 (project g)) = _
  simp [ha, compact]

private theorem separate_shear (k l u : G) (x : 𝕜) :
    p k * (upper P x * q (k * u * l)) * p l = k * (upper P x * q u) * l := by
  have hc := factors_commute P k (upper P x)
  rw [p_upper] at hc
  simp only [q_mul, mul_assoc, ← hc.left_comm, (factors_commute P l l).eq, (factors P).mul_eq]
  rw [← mul_assoc, (factors P).mul_eq]

attribute [local instance] msPair bsPair
private local instance : T2Space X := by infer_instance
private local instance : IsProbabilityMeasure (pairLaw K) := ⟨Measure.haarMeasure_self⟩

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ν : Measure 𝕜) [ν.IsAddHaarMeasure]

/-- The shear integral vanishes for every complementary coordinate. -/
def HasZeroShearIntegral (f : G → ℂ) : Prop :=
  ∀ u : G, (∫ x, f (upper P x * q u) ∂ν) = 0

section
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] (m : Measure Y) [IsProbabilityMeasure m]

private theorem integrable_translated_shear {a b : Y → G}
    (ha : Continuous a) (hb : Continuous b)
    (f : Test) (v : G) :
    Integrable (uncurry fun t : Y => fun x => f.val.val ((a t)⁻¹ * (upper P x * v) * b t))
      (m.prod ν) := by
  have h := (((isCompact_range ha).mul f.property.isCompact).mul (isCompact_range hb).inv).mul
    (isCompact_singleton (x := v⁻¹))
  apply ((ArchimedeanGL.continuous K 2 f.val).comp
    (((ha.comp continuous_fst).inv.mul (((continuous_upper P).comp continuous_snd).mul
      continuous_const)).mul (hb.comp continuous_fst))).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ.prod (h.image (continuous_upperEntry P)))
  rintro ⟨t,x⟩ hx
  change f.val.val ((a t)⁻¹ * (upper P x * v) * b t) ≠ 0 at hx
  refine ⟨mem_univ _, upper P x, ?_, by simp [upperEntry, upper]⟩
  exact ⟨_, ⟨_, ⟨_, mem_range_self t, _, subset_tsupport _ hx, rfl⟩,
    _, inv_mem_inv.mpr (mem_range_self t), rfl⟩, _, mem_singleton _, by simp [mul_assoc]⟩

private theorem shear_average_zero {a b : Y → G}
    (ha : Continuous a) (hb : Continuous b)
    (f : Test) (v : G) (h : ∀ t, (∫ x, f.val.val ((a t)⁻¹ * (upper P x * v) * b t) ∂ν) = 0) :
    (∫ x, (∫ t, f.val.val ((a t)⁻¹ * (upper P x * v) * b t) ∂m) ∂ν) = 0 := by
  rw [← integral_integral_swap (integrable_translated_shear P ν m ha hb f v)]
  simp only [h, integral_zero]

end

theorem HasZeroShearIntegral.fullAverage {f : Test} (hf : HasZeroShearIntegral P ν f.val.val)
    (hb : BiInvariant P f.val.val) : HasZeroShearIntegral P ν (fullAverage f).val.val := by
  intro u
  refine shear_average_zero P ν (pairLaw K) (a := fun t : X => t.1.val) (b := fun t : X => t.2.val)
    (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
    f (q u) ?_
  intro t
  obtain ⟨a, ha⟩ := first_unitary P t.1⁻¹
  obtain ⟨b, hb'⟩ := first_unitary P t.2
  change p t.1.val⁻¹ = compact P a at ha
  simp only [← separate_shear P t.1.val⁻¹ t.2.val u, ha, hb', hb.2]
  exact hf _

variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
  [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]

theorem fullAverage_signed_shear (s : KPSplitPair K)
    (h : let t := s.tests K (factors P)
         placeMass P μ (unitaryLaw P) t.1 + s.coeff * placeMass P μ (unitaryLaw P) t.2 = 0) :
    HasZeroShearIntegral P ν (fullAverage (signedKernel P μ s)).val.val := by
  refine HasZeroShearIntegral.fullAverage P ν ?_ (signedKernel_invariant P μ s)
  intro u
  simpa only [compact, map_one, one_mul, mul_one] using signedKernel_shear P μ ν s h u 1 1

end Langlands.KazhdanPatterson.KPArchRadial
