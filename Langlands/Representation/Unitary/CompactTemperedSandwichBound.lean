import Langlands.Representation.Unitary.TemperedConvolutionOperator
import Langlands.Representation.Unitary.IntegratedActionLeftTranslationProof
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Order.Compact

/-! # Spherical bounds for compactly smoothed tempered operators -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal InnerProductSpace Pointwise

set_option autoImplicit false

namespace Langlands.Analysis

variable {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)

local notation "nconv" => nonnegativeConvolution μ

omit [Group G] in
private theorem lintegral_le_of_support_subset {f : G → ℝ≥0∞} {L : Set G} {A : ℝ≥0∞}
    (hs : Function.support f ⊆ L) (hb : ∀ x, f x ≤ A) : (∫⁻ x, f x ∂μ) ≤ A * μ L := by
  refine (lintegral_mono (g := L.indicator (fun _ => A)) fun x => ?_).trans
    (lintegral_indicator_const_le L A)
  by_cases hx : x ∈ L
  · simpa only [indicator_of_mem hx] using hb x
  · rw [indicator_of_notMem hx, Function.notMem_support.mp (fun h => hx (hs h))]

private theorem support_nonnegativeConvolution_subset {f g : G → ℝ≥0∞} {L R : Set G}
    (hL : Function.support f ⊆ L) (hR : Function.support g ⊆ R) :
    Function.support (nconv f g) ⊆ L * R := by
  intro z hz
  by_contra hzr
  have hzero (x : G) : f x * g (x⁻¹ * z) = 0 := by
    by_cases hx : f x = 0
    · rw [hx, zero_mul]
    · have hnot : x⁻¹ * z ∉ Function.support g := fun hy =>
        hzr (by simpa using Set.mul_mem_mul (hL hx) (hR hy))
      rw [Function.notMem_support.mp hnot, mul_zero]
  exact hz (by simp only [nonnegativeConvolution, MeasureTheory.mlconvolution, hzero, lintegral_zero])

private theorem nonnegativeConvolution_le_of_bound {f g : G → ℝ≥0∞} {A : ℝ≥0∞}
    (hg : ∀ x, g x ≤ A) (hA : A < ⊤) (z : G) :
    nconv f g z ≤ (∫⁻ x, f x ∂μ) * A := by
  calc
    _ ≤ ∫⁻ x, f x * A ∂μ := lintegral_mono fun x => mul_le_mul' le_rfl (hg (x⁻¹ * z))
    _ = _ := lintegral_mul_const' A f hA.ne

section Compact

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  [IsFiniteMeasureOnCompacts μ]

omit [T2Space G] [BorelSpace G] in
private theorem compact_convolution_square_comparison {F w : G → ℝ≥0∞} {L : Set G} {A : ℝ≥0∞}
    (hL : IsCompact L) (hFs : Function.support F ⊆ L) (hFb : ∀ x, F x ≤ A) (hA : A < ⊤)
    (hw : Continuous w) (hwp : ∀ x, 0 < w x) (hwf : ∀ x, w x < ⊤) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ (let W := nconv (fun x => F x⁻¹) F
      ∀ x, nconv W W x ≤ B * w x) := by
  let Fi (x : G) := F x⁻¹
  let W := nconv Fi F
  let R := L⁻¹ * L
  have hR : IsCompact R := hL.inv.mul hL
  have hFis : Function.support Fi ⊆ L⁻¹ := fun _ hx => hFs hx
  have hWs : Function.support W ⊆ R := support_nonnegativeConvolution_subset μ hFis hFs
  let C := (A * μ L⁻¹) * A
  have hC : C < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hA (hL.inv.measure_lt_top)) hA
  have hWb (x : G) : W x ≤ C :=
    (nonnegativeConvolution_le_of_bound μ hFb hA x).trans
      (mul_le_mul' (lintegral_le_of_support_subset μ hFis fun x => hFb x⁻¹) le_rfl)
  let D := (C * μ R) * C
  have hD : D < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hC hR.measure_lt_top) hC
  have hWWs : Function.support (nconv W W) ⊆ R * R :=
    support_nonnegativeConvolution_subset μ hWs hWs
  have hWWb (x : G) : nconv W W x ≤ D :=
    (nonnegativeConvolution_le_of_bound μ hWb hC x).trans
      (mul_le_mul' (lintegral_le_of_support_subset μ hWs hWb) le_rfl)
  obtain ⟨y, _, hy⟩ :=
    ((hR.mul hR).insert 1).exists_isMinOn (insert_nonempty 1 _) hw.continuousOn
  refine ⟨D / w y, ENNReal.mul_lt_top hD (ENNReal.inv_lt_top.mpr (hwp y)), ?_⟩
  change ∀ x, nconv W W x ≤ (D / w y) * w x
  intro x
  by_cases hx : x ∈ R * R
  · calc
      nconv W W x ≤ D := hWWb x
      _ = (D / w y) * w y := by
        rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel (hwp y).ne' (hwf y).ne, mul_one]
      _ ≤ _ := mul_le_mul' le_rfl (hy (mem_insert_of_mem _ hx))
  · rw [Function.notMem_support.mp fun hx' => hx (hWWs hx')]
    exact zero_le

omit [IsFiniteMeasureOnCompacts μ] in
private theorem exists_compact_biinvariant_majorant (K : Subgroup G) [CompactSpace K]
    {f : G → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ (L : Set G) (A : ℝ≥0∞) (F : G → ℝ≥0∞),
      IsCompact L ∧ A < ⊤ ∧ Measurable F ∧ Function.support F ⊆ L ∧
      (∀ x, ‖f x‖ₑ ≤ F x ∧ F x ≤ A) ∧
      (∀ (k : K) x, F (k.val * x) = F x) ∧ (∀ (k : K) x, F (x * k.val) = F x) := by
  let L := (K : Set G) * tsupport f * (K : Set G)
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hL : IsCompact L := (hK.mul hfc).mul hK
  obtain ⟨b, hb⟩ := (hfc.image hf.norm).bddAbove
  let A := ENNReal.ofReal b
  let F := L.indicator (fun _ => A)
  have hs : Function.support F ⊆ L := by
    intro x hx
    by_contra hxL
    exact hx (indicator_of_notMem hxL _)
  have hleft (k : K) {x : G} (hx : x ∈ L) : k.val * x ∈ L := by
    obtain ⟨p, ⟨u, hu, y, hy, rfl⟩, v, hv, rfl⟩ := hx
    have hku : k.val * u ∈ K := K.mul_mem k.property hu
    have hmem : (k.val * u * y) * v ∈ L := Set.mul_mem_mul (Set.mul_mem_mul hku hy) hv
    rwa [show k.val * (u * y * v) = (k.val * u * y) * v by simp only [mul_assoc]]
  have hright (k : K) {x : G} (hx : x ∈ L) : x * k.val ∈ L := by
    obtain ⟨p, hp, v, hv, rfl⟩ := hx
    have hvk : v * k.val ∈ K := K.mul_mem hv k.property
    have hmem : p * (v * k.val) ∈ L := Set.mul_mem_mul hp hvk
    rwa [mul_assoc]
  have hleft_iff (k : K) (x : G) : k.val * x ∈ L ↔ x ∈ L :=
    ⟨fun h => by simpa only [Subgroup.coe_inv, inv_mul_cancel_left] using hleft k⁻¹ h, hleft k⟩
  have hright_iff (k : K) (x : G) : x * k.val ∈ L ↔ x ∈ L :=
    ⟨fun h => by simpa only [Subgroup.coe_inv, mul_inv_cancel_right] using hright k⁻¹ h, hright k⟩
  refine ⟨L, A, F, hL, ENNReal.ofReal_lt_top,
    measurable_const.indicator hL.isClosed.measurableSet, hs, ?_, ?_, ?_⟩
  · intro x
    have hA (x : G) : F x ≤ A := by
      by_cases hx : x ∈ L <;> simp [F, hx]
    refine ⟨?_, hA x⟩
    by_cases hx : x ∈ Function.support f
    · have hxs : x ∈ tsupport f := subset_tsupport f hx
      have hxL : x ∈ L := by
        simpa using Set.mul_mem_mul (Set.mul_mem_mul K.one_mem hxs) K.one_mem
      have hxb : ‖f x‖ ≤ b := hb (mem_image_of_mem (fun z => ‖f z‖) hxs)
      change ‖f x‖ₑ ≤ L.indicator (fun _ => A) x
      rw [show ‖f x‖ₑ = ENNReal.ofReal ‖f x‖ from by simp, indicator_of_mem hxL]
      exact ENNReal.ofReal_le_ofReal hxb
    · simp [Function.notMem_support.mp hx]
  · intro k x
    by_cases hx : x ∈ L
    · exact (indicator_of_mem ((hleft_iff k x).2 hx) _).trans
        (indicator_of_mem hx (fun _ => A)).symm
    · exact (indicator_of_notMem (mt (hleft_iff k x).1 hx) _).trans
        (indicator_of_notMem hx _).symm
  · intro k x
    by_cases hx : x ∈ L
    · exact (indicator_of_mem ((hright_iff k x).2 hx) _).trans
        (indicator_of_mem hx (fun _ => A)).symm
    · exact (indicator_of_notMem (mt (hright_iff k x).1 hx) _).trans
        (indicator_of_notMem hx _).symm

end Compact

section Weight

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [IsMulLeftInvariant μ]

private theorem weighted_nonnegativeConvolution_translate_bound {f g w : G → ℝ≥0∞}
    {L R : Set G} {B C : ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hw : Measurable w)
    (hfs : Function.support f ⊆ L) (hgs : Function.support g ⊆ R)
    (hL : ∀ x ∈ L, ∀ y, w (x * y) ≤ B * w y)
    (hR : ∀ y ∈ R, ∀ x, w (x * y) ≤ C * w x) (a : G) :
    (∫⁻ z, nconv f (fun y => g (a⁻¹ * y)) z * w z ∂μ) ≤
      ((∫⁻ x, f x ∂μ) * (∫⁻ y, g y ∂μ) * B * C) * w a := by
  rw [nonnegativeConvolutionIntegral μ f (fun y => g (a⁻¹ * y)) w hf (by fun_prop) hw]
  have htrans (x : G) :
      (∫⁻ y, g (a⁻¹ * y) * w (x * y) ∂μ) = ∫⁻ y, g y * w (x * (a * y)) ∂μ := by
    simpa only [inv_mul_cancel_left] using
      (lintegral_mul_left_eq_self (μ := μ) (fun y => g (a⁻¹ * y) * w (x * y)) a).symm
  simp_rw [htrans]
  calc
    _ ≤ ∫⁻ x, f x * (∫⁻ y, g y * (B * (C * w a)) ∂μ) ∂μ := by
      refine lintegral_mono fun x => ?_
      by_cases hx : f x = 0
      · simp [hx]
      refine mul_le_mul' le_rfl (lintegral_mono fun y => ?_)
      by_cases hy : g y = 0
      · simp [hy]
      exact mul_le_mul' le_rfl ((hL x (hfs hx) (a * y)).trans (mul_le_mul' le_rfl (hR y (hgs hy) a)))
    _ = _ := by
      rw [lintegral_mul_const _ hg, lintegral_mul_const _ hf]
      simp only [mul_assoc]

end Weight

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : G →* (H →L[ℂ] H))
  (hπ : ∀ a x y, ⟪π a x, π a y⟫_ℂ = ⟪x, y⟫_ℂ)
  (hπm : ∀ x, AEStronglyMeasurable (fun a => π a x) μ)
  {K : Subgroup G} (ν : Measure K)

omit [MeasurableSpace G] [CompleteSpace H] in
include hπ in
private theorem unitary_norm (a : G) : ∀ v, ‖π a v‖ = ‖v‖ :=
  (LinearMap.norm_map_iff_inner_map_map (π a)).2 (hπ a)

local notation "op" => integratedIsometricAction μ π (unitary_norm π hπ) hπm

/-- Two fixed compactly supported smoothings bound the operator at a translate
by the spherical weight there. -/
def CompactTemperedSandwichBoundStatement [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [BorelSpace G] [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ]
    [IsMulLeftInvariant μ] [IsInvInvariant μ] [IsFiniteMeasureOnCompacts μ]
    [CompactSpace K] [IsProbabilityMeasure ν] : Prop :=
  ∀ (V : Submodule ℂ H), Dense (V : Set H) →
    (∀ v ∈ V, ∀ p : ℝ, 2 < p →
      MemLp (fun a => ⟪v, π a v⟫_ℂ) (ENNReal.ofReal p) μ) →
    ∀ w : G → ℝ≥0∞, Continuous w → (∀ a, 0 < w a) → (∀ a, w a < ⊤) →
      (∀ a, w a⁻¹ = w a) → HasSphericalProductFormula ν w →
      (∀ L : Set G, IsCompact L → ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ x ∈ L, ∀ y,
        w (x * y) ≤ B * w y ∧ w (y * x) ≤ B * w y) →
      ∀ (f g : G → ℂ) (hf : Continuous f) (hg : Continuous g)
        (hfc : HasCompactSupport f) (hgc : HasCompactSupport g),
        ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ a : G, ENNReal.ofReal
          ‖op f (hf.integrable_of_hasCompactSupport hfc) *
            π a * op g (hg.integrable_of_hasCompactSupport hgc)‖ ≤ B * w a

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [IsMulLeftInvariant μ] [IsInvInvariant μ]
  [IsFiniteMeasureOnCompacts μ] [CompactSpace K] [IsProbabilityMeasure ν]

set_option maxHeartbeats 600000 in
theorem compactTemperedSandwichBound : CompactTemperedSandwichBoundStatement μ π hπ hπm ν := by
  intro V hV hLp w hw hwp hwf hwi hwprod hwL f g hf hg hfc hgc
  obtain ⟨L, A, F, hL, hA, hF, hFs, hFdom, hFl, _⟩ :=
    exists_compact_biinvariant_majorant K hf hfc
  obtain ⟨R, C, Q, hR, hC, hQ, hQs, hQdom, _, hQr⟩ :=
    exists_compact_biinvariant_majorant K hg hgc
  obtain ⟨B, hB, hBl⟩ := hwL L hL
  obtain ⟨D, hD, hDr⟩ := hwL R hR
  have hMF : (∫⁻ x, F x ∂μ) < ⊤ :=
    (lintegral_le_of_support_subset μ hFs fun x => (hFdom x).2).trans_lt
      (ENNReal.mul_lt_top hA hL.measure_lt_top)
  have hMQ : (∫⁻ x, Q x ∂μ) < ⊤ :=
    (lintegral_le_of_support_subset μ hQs fun x => (hQdom x).2).trans_lt
      (ENNReal.mul_lt_top hC hR.measure_lt_top)
  let J := (∫⁻ x, F x ∂μ) * (∫⁻ x, Q x ∂μ) * B * D
  have hJ : J < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hMF hMQ) hB) hD
  refine ⟨J, hJ, fun a => ?_⟩
  let Qa (x : G) := Q (a⁻¹ * x)
  let Fa := nconv F Qa
  have hQa : Measurable Qa := by dsimp [Qa]; fun_prop
  have hFa : Measurable Fa := measurable_nonnegativeConvolution μ hF hQa
  have hFaMass : (∫⁻ z, Fa z ∂μ) < ⊤ := by
    rw [nonnegativeConvolution_mass μ hF hQa]
    change (∫⁻ x, F x ∂μ) * (∫⁻ x, Q (a⁻¹ * x) ∂μ) < ⊤
    rw [lintegral_mul_left_eq_self]
    exact ENNReal.mul_lt_top hMF hMQ
  let Ra := (fun x : G => a * x) '' R
  have hRa : IsCompact Ra := hR.image (continuous_const.mul continuous_id)
  have hQas : Function.support Qa ⊆ Ra := fun x hx =>
    ⟨a⁻¹ * x, hQs hx, mul_inv_cancel_left a x⟩
  have hFas : Function.support Fa ⊆ L * Ra :=
    support_nonnegativeConvolution_subset μ hFs hQas
  have hFaB (x : G) : Fa x ≤ (∫⁻ z, F z ∂μ) * C :=
    nonnegativeConvolution_le_of_bound μ (fun y => (hQdom (a⁻¹ * y)).2) hC x
  obtain ⟨M, hM, hFaWW⟩ := compact_convolution_square_comparison μ (hL.mul hRa)
    hFas hFaB (ENNReal.mul_lt_top hMF hC) hw hwp hwf
  have hFal (k : K) (x : G) : Fa (k.val * x) = Fa x := nonnegativeConvolution_leftInvariant μ (hFl k) x
  have hFar (k : K) (x : G) : Fa (x * k.val) = Fa x :=
    nonnegativeConvolution_rightInvariant μ (fun y => by
      change Q (a⁻¹ * (y * k.val)) = Q (a⁻¹ * y)
      rw [← mul_assoc, hQr]) x
  have hFaWeight : (∫⁻ z, Fa z * w z ∂μ) ≤ J * w a :=
    weighted_nonnegativeConvolution_translate_bound μ hF hQ hw.measurable hFs hQs
      (fun x hx y => (hBl x hx y).1) (fun x hx y => (hDr x hx y).2) a
  let ga (x : G) := g (a⁻¹ * x)
  have hfi : Integrable f μ := hf.integrable_of_hasCompactSupport hfc
  have hgi : Integrable g μ := hg.integrable_of_hasCompactSupport hgc
  have hgai : Integrable ga μ := hgi.comp_mul_left a⁻¹
  obtain ⟨hci, hc⟩ := integratedActionConvolution G H μ π (unitary_norm π hπ) hπm f ga hfi hgai
  have hOp : op (Langlands.Hecke.convolutionIntegral μ f ga) hci = op f hfi * π a * op g hgi := by
    have haop : op ga hgai = π a * op g hgi := ContinuousLinearMap.ext fun v =>
      (integratedActionLeftTranslation G H μ π (unitary_norm π hπ) hπm g hgi v a).2.symm
    change op (fun z => ∫ x, f x * ga (x⁻¹ * z) ∂μ) hci = _
    rw [hc, haop, mul_assoc]
    rfl
  have hdom (z : G) : ‖Langlands.Hecke.convolutionIntegral μ f ga z‖ₑ ≤ Fa z := by
    calc
      _ ≤ nconv (fun x => ‖f x‖ₑ) (fun x => ‖ga x‖ₑ) z := by
        simpa only [Langlands.Hecke.convolutionIntegral, nonnegativeConvolution,
          MeasureTheory.mlconvolution, enorm_mul] using
          enorm_integral_le_lintegral_enorm (μ := μ) (fun x => f x * ga (x⁻¹ * z))
      _ ≤ Fa z := nonnegativeConvolution_mono μ
        (fun x => (hFdom x).1) (fun y => (hQdom (a⁻¹ * y)).1) z
  rw [← hOp]
  refine (temperedConvolutionOperatorBound μ π hπ hπm ν V hV hLp _ hci Fa w hFa hw.measurable
    hdom hFal hFar hwi hwprod hFaMass
    (hFaWeight.trans_lt (ENNReal.mul_lt_top hJ (hwf a))) M hM hFaWW).trans hFaWeight

end Langlands.Analysis
