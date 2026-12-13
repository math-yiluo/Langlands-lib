import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-! # Compact weights and a change of variables for subgroup averages -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Topology Set Function
open scoped Pointwise CompactlySupported

namespace Langlands.QuotientIntegration

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B] [LocallyCompactSpace B]
  [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  {j : B →* G} (hj : IsClosedEmbedding j) (β : Measure B) [IsHaarMeasure β]
  [IsMulRightInvariant β]

theorem descent_regular (μ : Measure B) [IsHaarMeasure μ] : μ.Regular := by
  let : IsLocallyFiniteMeasure μ := by
    constructor
    intro x
    obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
    exact ⟨K,hx,hK.measure_lt_top⟩
  exact Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ

include hj in
omit [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B] in
/-- A compact weight whose subgroup average is one on the saturation of a compact set. -/
theorem exists_descent_weight {K : Set G} (hK : IsCompact K) :
    ∃ w : G → ℝ, Continuous w ∧ HasCompactSupport w ∧ (∀ x, 0 ≤ w x) ∧
      ∀ x : G, (∃ k ∈ K, x * k⁻¹ ∈ j.range) → (∫ b, w (j b * x) ∂β) = 1 := by
  let D := j.range
  let : SecondCountableTopology D := TopologicalSpace.Subtype.secondCountableTopology (D : Set G)
  have hD : IsClosed (D : Set G) := hj.isClosed_range
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  let e : B ≃ₜ* D := {
    toMulEquiv := MulEquiv.ofBijective j.rangeRestrict
      ⟨fun _ _ h => hj.injective (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
    continuous_toFun := hj.continuous.subtype_mk _
    continuous_invFun := by
      rw [hj.isEmbedding.continuous_iff]
      convert (continuous_subtype_val : Continuous (Subtype.val : D → G)) using 1
      funext x
      exact congrArg Subtype.val ((MulEquiv.ofBijective j.rangeRestrict
        ⟨fun _ _ h => hj.injective (congrArg Subtype.val h), j.rangeRestrict_surjective⟩).apply_symm_apply x) }
  have : IsHaarMeasure (β.map e) := e.isHaarMeasure_map β
  have : (β.map e).Regular := descent_regular _
  have : IsMulRightInvariant (β.map e) := isMulRightInvariant_map e β
  obtain ⟨w,hw,hn⟩ := realQuotientCompactNormalization D hD (β.map e)
    (leftQuotientMap D '' K) (hK.image continuous_quotient_mk')
  refine ⟨w,w.continuous,w.hasCompactSupport,hw,fun x hx => ?_⟩
  obtain ⟨k,hk,hx⟩ := hx
  have he := hn x ⟨k,hk,Quotient.sound (QuotientGroup.rightRel_apply.mpr hx)⟩
  rw [integral_map (φ := (e : B → D)) (f := fun h : D => w (h.val * x)) e.continuous.measurable.aemeasurable
    (w.continuous.comp (continuous_subtype_val.mul_const x)).aestronglyMeasurable] at he
  exact he

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {w F : G → ℂ}

include hj in
omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space B]
  [LocallyCompactSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace G] [BorelSpace G] in
private theorem descent_product_support (hw : HasCompactSupport w) (hF : HasCompactSupport F) :
    HasCompactSupport (fun p : B × G => w p.2 * F (j p.1 * p.2)) := by
  refine HasCompactSupport.intro ((hj.isCompact_preimage (hF.mul hw.inv)).prod hw) ?_
  intro p hp
  by_cases hx : p.2 ∈ tsupport w
  · have hy : j p.1 * p.2 ∉ tsupport F := by
      intro hy
      exact hp ⟨⟨_,hy,p.2⁻¹,by simpa,by simp⟩,hx⟩
    simp [image_eq_zero_of_notMem_tsupport hy]
  · simp [image_eq_zero_of_notMem_tsupport hx]

include hj in
omit [β.IsMulRightInvariant] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B] in
private theorem descent_swap (hw : Continuous w) (hws : HasCompactSupport w)
    (hF : Continuous F) (hFs : HasCompactSupport F) :
    (∫ b, ∫ x, w x * F (j b * x) ∂μ ∂β) = ∫ x, w x * (∫ b, F (j b * x) ∂β) ∂μ := by
  simp_rw [← integral_const_mul]
  exact integral_integral_swap_of_hasCompactSupport (f := fun b x => w x * F (j b * x)) ((hw.comp continuous_snd).mul
    (hF.comp ((hj.continuous.comp continuous_fst).mul continuous_snd)))
    (descent_product_support hj hws hFs)

include hj in
/-- The compact correlation of two tests, with both orders of integration. -/
theorem descent_correlation (hw : Continuous w) (hws : HasCompactSupport w)
    (hF : Continuous F) (hFs : HasCompactSupport F) :
    let g := fun b => ∫ x, w x * F (j b * x) ∂μ
    Continuous g ∧ HasCompactSupport g ∧
    (∫ b, g b ∂β) = (∫ x, w x * (∫ b, F (j b * x) ∂β) ∂μ) ∧
    (∫ b, g b ∂β) = ∫ x, F x * (∫ b, w (j b * x) ∂β) ∂μ := by
  intro g
  refine ⟨?_,?_,descent_swap hj β μ hw hws hF hFs,?_⟩
  · apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (μ := μ) hws
    · exact ((hw.comp continuous_snd).mul (hF.comp
        ((hj.continuous.comp continuous_fst).mul continuous_snd))).continuousOn
    · intro b x _ hx
      simp [image_eq_zero_of_notMem_tsupport hx]
  · refine HasCompactSupport.intro (hj.isCompact_preimage (hFs.mul hws.inv)) ?_
    intro b hb
    apply integral_eq_zero_of_ae
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ tsupport w
    · have hy : j b * x ∉ tsupport F := by
        intro hy
        exact hb ⟨_,hy,x⁻¹,by simpa,by simp⟩
      simp [image_eq_zero_of_notMem_tsupport hy]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · have : β.Regular := descent_regular _
    have : β.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant β
    rw [← descent_swap hj β μ hF hFs hw hws, ← integral_inv_eq_self g β]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    dsimp only [g]
    rw [← integral_mul_left_eq_self (μ := μ) (fun x => w x * F (j b⁻¹ * x)) (j b)]
    simp only [map_inv, inv_mul_cancel_left, mul_comm (w _)]

end Langlands.QuotientIntegration
