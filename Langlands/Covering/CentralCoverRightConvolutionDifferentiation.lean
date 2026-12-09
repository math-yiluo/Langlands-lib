import Langlands.Automorphic.GroupSchemePlotSmoothIntegral
import Langlands.Covering.CentralCoverConvolutionKernelDerivative
import Langlands.Covering.CentralCoverWeightedSiegelMeasure
import Langlands.Topology.CompactBorelSection
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Differentiation of right convolution on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set
open scoped BigOperators CategoryTheory.MonObj Pointwise Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π) {h f : E → ℂ}
  {d : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "μ" => coverHaarMeasure hπ
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Act" => plotSmoothEnvelopingAction F G hsmooth hcalc

theorem coverRightConvolution_eq_integral (h f : E → ℂ) (x : E) :
    coverRightConvolution hπ h f x = ∫ z, f z * h (x⁻¹ * z) ∂μ := by
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  simpa only [coverRightConvolution, inv_mul_cancel_left, mul_comm] using
    integral_mul_left_eq_self («μ» := μ) (fun z => f z * h (x⁻¹ * z)) x

theorem coverRightConvolution_integrable (hh : Continuous h) (hc : HasCompactSupport h)
    (hf : LocallyIntegrable f μ) (x : E) :
    Integrable (fun a => h a * f (x * a)) μ := by
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  let k (z : E) := h (x⁻¹ * z)
  have hk : Continuous k := hh.comp (continuous_const.mul continuous_id)
  have hkc : HasCompactSupport k := hc.comp_homeomorph (Homeomorph.mulLeft x⁻¹)
  obtain ⟨B, hB⟩ := hkc.exists_bound_of_continuous hk
  have hs : Function.support (fun z => f z • k z) ⊆ tsupport k := by
    intro z hz
    by_contra hn
    exact hz (show f z • k z = 0 by rw [image_eq_zero_of_notMem_tsupport hn, smul_zero])
  have hi : Integrable (fun z => f z • k z) μ :=
    (integrableOn_iff_integrable_of_support_subset hs).mp
      ((hf.integrableOn_isCompact hkc).smul_bdd B hk.aestronglyMeasurable
        (Eventually.of_forall hB))
  simpa only [Function.comp_def, k, inv_mul_cancel_left, smul_eq_mul, mul_comm] using
    (measurePreserving_mul_left μ x).integrable_comp_of_integrable hi

theorem coverRightConvolution_rightInvariant {L : Subgroup E}
    (hL : IsLeftInvariantUnder L h) : IsRightInvariantUnder L (coverRightConvolution hπ h f) := by
  intro l hl x
  rw [coverRightConvolution_eq_integral, coverRightConvolution_eq_integral]
  simp only [mul_inv_rev, mul_assoc, hL _ (L.inv_mem hl)]

include hπ in
/-- A compact weighted average of translates has an archimedean slice whose
enveloping derivatives at the identity are the averages of the translated derivatives. -/
theorem integratedCoverSlice {Ω : Type v} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (ν : Measure Ω)
    (a : Ω → E) (ha : Continuous a) (w : Ω → ℂ) (hw : Integrable w ν)
    (hh : IsSmoothFunction π h) :
    ∃ g : InfinitePlotSmoothFunctions F G,
      (∀ᶠ y in 𝓝 (1 : E), (∫ z, w z * h (a z * y) ∂ν) = g.val (infinite F G (π y))) ∧
      ∀ D : AdelicEnvelopingAlgebra F G hsmooth,
        (Act D g).val 1 = ∫ z, w z * coverEnvelopingValue hcalc hh D (a z) ∂ν := by
  classical
  let := hπ.t2Space
  let := fun p : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F p
  let := smoothChartedSpace F G hsmooth
  obtain ⟨L, hL, hFixed⟩ := hh.2.2
  choose s hs using hh.2.1
  let δ (b : E) (z : Ω) : E := b⁻¹ * a z
  let α (b : E) (z : Ω) : M := infinite F G (π (δ b z))
  have hδ (b : E) : Continuous (δ b) := continuous_const.mul ha
  have hα (b : E) : Continuous (α b) :=
    (infinite F G).continuous.comp (hπ.isCoveringMap.continuous.comp (hδ b))
  have hlocal (b : E) :
      ∃ V : Set Ω, IsOpen V ∧ (∀ z, a z = b → z ∈ V) ∧
        ∃ U ∈ 𝓝 (1 : E), ∀ z ∈ V, ∀ y ∈ U,
          h (a z * y) = (s b).val (α b z * infinite F G (π y)) := by
    have hmul : Continuous (fun p : E × E => p.1 * p.2) :=
      continuous_fst.mul continuous_snd
    have hnear := hmul.continuousAt (x := ((1 : E), (1 : E)))
    have hpre := (show Tendsto (fun p : E × E => p.1 * p.2) (𝓝 (1, 1)) (𝓝 1) by
      simpa only [ContinuousAt, mul_one] using hnear)
        ((hs b).eventually_apply_infinite hπ hL hFixed)
    rw [nhds_prod_eq] at hpre
    obtain ⟨W, hW, U, hU, hWU⟩ := Filter.mem_prod_iff.mp hpre
    obtain ⟨V, hVW, hVo, hV1⟩ := mem_nhds_iff.mp hW
    refine ⟨δ b ⁻¹' V, hVo.preimage (hδ b), ?_, U, hU, fun z hz y hy => ?_⟩
    · intro z hz
      change b⁻¹ * a z ∈ V
      simpa only [hz, inv_mul_cancel] using hV1
    have heq : h (b * (δ b z * y)) = (s b).val (infinite F G (π (δ b z * y))) :=
      hWU (show (δ b z, y) ∈ W ×ˢ U from ⟨hVW hz, hy⟩)
    simpa only [α, δ, ← mul_assoc, mul_inv_cancel, one_mul, map_mul] using heq
  choose V hVo hV U hU hloc using hlocal
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun z _ => mem_iUnion.mpr ⟨a z, hV (a z) z rfl⟩)
  obtain ⟨k, hk, hkChoose⟩ := Langlands.Topology.exists_measurable_patch_choice
    V (fun b => (hVo b).measurableSet) (fun b _ => b) (fun _ => measurable_const) J
  have hkV (z : Ω) : k z ∈ J ∧ z ∈ V (k z) := by
    have hz : ∃ b ∈ J, z ∈ V b := by
      obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp (hJ (mem_univ z))
      exact ⟨b, hb, hzb⟩
    obtain ⟨b, hb, hz, heq⟩ := hkChoose z hz
    change k z = b at heq
    rw [heq]
    exact ⟨hb, hz⟩
  let W := ⋂ b ∈ J, U b
  have hW : W ∈ 𝓝 (1 : E) := (Filter.biInter_finset_mem J).mpr fun b _ => hU b
  have hglue {y : E} (hy : y ∈ W) (z : Ω) :
      h (a z * y) = (s (k z)).val (α (k z) z * infinite F G (π y)) :=
    hloc (k z) z (hkV z).2 y (mem_iInter₂.mp hy (k z) (hkV z).1)
  let g (z : Ω) := w z • plotSmoothLeftTranslation F G (α (k z) z) (s (k z))
  let bval (D : AdelicEnvelopingAlgebra F G hsmooth) (b : E) (z : Ω) (t : M) :=
    (Act D (s b)).val (α b z * t)
  have hAct (D : AdelicEnvelopingAlgebra F G hsmooth) (z : Ω) (t : M) :
      (Act D (g z)).val t = w z * bval D (k z) z t := by
    simp only [g, bval, map_smul, plotSmoothEnvelopingAction_leftTranslation hcalc]
    rfl
  have hCont (D : AdelicEnvelopingAlgebra F G hsmooth) (b : E) :
      Continuous (fun p : M × Ω => bval D b p.2 p.1) :=
    ((isPlotSmooth_iff_contMDiff F G hsmooth _).mp (Act D (s b)).property).continuous.comp
      (((hα b).comp continuous_snd).mul continuous_fst)
  have hMeas (D : AdelicEnvelopingAlgebra F G hsmooth) (t : M) :
      AEStronglyMeasurable (fun z => (Act D (g z)).val t) ν := by
    simp only [hAct]
    refine hw.1.mul (Measurable.aestronglyMeasurable ?_)
    intro B hB
    have hpre : (fun z => bval D (k z) z t) ⁻¹' B =
        ⋃ b ∈ (J : Set E), k ⁻¹' {b} ∩ (fun z => bval D b z t) ⁻¹' B := by
      ext z
      simp only [mem_preimage, mem_iUnion, Finset.mem_coe, mem_inter_iff, mem_singleton_iff]
      constructor
      · exact fun hz => ⟨k z, (hkV z).1, rfl, hz⟩
      · rintro ⟨b, _, hzb, hz⟩
        simpa only [hzb] using hz
    rw [hpre]
    exact MeasurableSet.biUnion J.finite_toSet.countable fun b _ =>
      (hk (measurableSet_singleton b)).inter
        (((hCont D b).comp (continuous_const.prodMk continuous_id)).measurable hB)
  have hDom (D : AdelicEnvelopingAlgebra F G hsmooth) (t : M) :
      ∃ O ∈ 𝓝 t, ∃ bound : Ω → ℝ, Integrable bound ν ∧
        ∀ z : Ω, ∀ y ∈ O, ‖(Act D (g z)).val y‖ ≤ bound z := by
    obtain ⟨O, hOc, hO⟩ := exists_compact_mem_nhds t
    choose C hC using fun b : E => (hOc.prod (isCompact_univ (X := Ω))).exists_bound_of_continuousOn
      (hCont D b).continuousOn
    refine ⟨O, hO, fun z => ‖w z‖ * ∑ b ∈ J, |C b|, hw.norm.mul_const _, fun z y hy => ?_⟩
    rw [hAct, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact ((hC (k z) (y, z) ⟨hy, mem_univ z⟩).trans (le_abs_self (C (k z)))).trans
      (Finset.single_le_sum (f := fun b => |C b|) (fun b _ => abs_nonneg (C b)) (hkV z).1)
  obtain ⟨gInt, hgInt⟩ := plotSmoothIntegral F G d hsmooth hcalc Ω ν g hMeas hDom
  refine ⟨gInt, ?_, fun D => ?_⟩
  · filter_upwards [hW] with y hy
    have hEval (t : M) : gInt.val t = ∫ z, (g z).val t ∂ν := by
      simpa only [map_one, Module.End.one_apply] using hgInt 1 t
    rw [hEval]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      change w z * h (a z * y) = w z * (s (k z)).val (α (k z) z * infinite F G (π y))
      rw [hglue hy z])
  · rw [hgInt]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hSlice : IsArchimedeanSlice π h (a z)
        (plotSmoothLeftTranslation F G (α (k z) z) (s (k z))).val :=
      IsArchimedeanSlice.of_eventually_apply_infinite <|
        (show ∀ᶠ y in 𝓝 (1 : E), y ∈ W from hW).mono fun _ hy => hglue hy z
    change (Act D (g z)).val 1 = w z * coverEnvelopingValue hcalc hh D (a z)
    rw [hAct, coverEnvelopingValue_of_slice hcalc hπ hh D hSlice]
    simp only [bval, plotSmoothEnvelopingAction_leftTranslation hcalc,
      plotSmoothLeftTranslation_apply]

private theorem coverRightConvolution_integrated_slice
    (hh : IsCoverTestFunction π h) (hf : LocallyIntegrable f μ) (x : E) :
    ∃ g : InfinitePlotSmoothFunctions F G,
      (∀ᶠ y in 𝓝 (1 : E), coverRightConvolution hπ h f (x * y) =
        g.val (infinite F G (π y))) ∧
      ∀ D : AdelicEnvelopingAlgebra F G hsmooth,
        (Act D g).val 1 = coverRightConvolution hπ (coverConvolutionKernelDerivative hπ hcalc hh D) f x := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  obtain ⟨N, hN, hN1⟩ := exists_compact_mem_nhds (1 : E)
  let C := ((fun y : E => x * y) '' N) * tsupport h
  have hC : IsCompact C := (hN.image (continuous_const.mul continuous_id)).mul hh.2.1
  have hCm := hC.isClosed.measurableSet
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let ν : Measure C := (μ).comap Subtype.val
  let fC (z : C) := f z.val
  have hfC : Integrable fC ν :=
    (integrableOn_iff_comap_subtypeVal hCm).mp (hf.integrableOn_isCompact hC)
  let a (z : C) : E := z.val⁻¹ * x
  have ha : Continuous a := continuous_subtype_val.inv.mul continuous_const
  have hInv := coverTestFunction_inv hsmooth hπ hh
  obtain ⟨g, hg, hD⟩ := integratedCoverSlice hπ hcalc ν a ha fC hfC hInv.1
  have hout (y : E) (hy : y ∈ N) (z : E) (hz : z ∉ C) : (x * y)⁻¹ * z ∉ tsupport h := by
    intro hs
    exact hz ⟨x * y, mem_image_of_mem _ hy, (x * y)⁻¹ * z, hs, mul_inv_cancel_left _ _⟩
  refine ⟨g, ?_, fun D => ?_⟩
  · filter_upwards [hN1, hg] with y hy hgy
    rw [coverRightConvolution_eq_integral, ← hgy]
    have heq (z : C) : (a z * y)⁻¹ = (x * y)⁻¹ * z.val := by simp [a, mul_inv_rev, mul_assoc]
    simp_rw [heq]
    rw [integral_subtype_comap hCm (fun z => f z * h ((x * y)⁻¹ * z))]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (hout y hy z hz), mul_zero]
  · rw [hD, coverRightConvolution_eq_integral]
    let k := coverConvolutionKernelDerivative hπ hcalc hh D
    have heq (z : C) : coverEnvelopingValue hcalc hInv.1 D (a z) = k (x⁻¹ * z.val) := by
      simp only [k, coverConvolutionKernelDerivative, mul_inv_rev, inv_inv, a]
    simp_rw [heq]
    rw [integral_subtype_comap hCm (fun z => f z * k (x⁻¹ * z))]
    have hk : tsupport k ⊆ tsupport h :=
      (coverConvolutionKernelDerivative_testFunction d hsmooth hcalc hπ hh D).2
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      have hn : x⁻¹ * z ∉ tsupport h := by
        simpa only [mul_one] using hout 1 (mem_of_mem_nhds hN1) z hz
      rw [image_eq_zero_of_notMem_tsupport (fun hz' => hn (hk hz')), mul_zero]

/-- A compact test function smooths a locally integrable input, and enveloping
differentiation passes to the right-convolution kernel. -/
def CoverRightConvolutionDifferentiationStatement : Prop :=
  ∀ (d : ℕ) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (hπ : IsFiniteCentralCovering π)
    (hh : IsCoverTestFunction π h), LocallyIntegrable f (coverHaarMeasure hπ) →
    (∀ x, Integrable (fun a => h a * f (x * a)) (coverHaarMeasure hπ)) ∧
    ∃ hSmooth : IsSmoothFunction π (coverRightConvolution hπ h f),
      ∀ D : AdelicEnvelopingAlgebra F G hsmooth,
        coverEnvelopingValue hcalc hSmooth D =
          coverRightConvolution hπ (coverConvolutionKernelDerivative hπ hcalc hh D) f

theorem coverRightConvolutionDifferentiation :
    CoverRightConvolutionDifferentiationStatement (π := π) (h := h) (f := f) := by
  intro d hs hcalc hπ hh hf
  let := fun p : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F p
  let := smoothChartedSpace F G hs
  choose g hg hD using coverRightConvolution_integrated_slice hπ hcalc hh hf
  obtain ⟨L, hL, hFixed⟩ := hh.2.2
  have hSmooth : IsSmoothFunction π (coverRightConvolution hπ h f) := by
    refine ⟨continuous_iff_continuousAt.mpr (fun x => ?_),
      fun x => ⟨g x, IsArchimedeanSlice.of_eventually_apply_infinite (hg x)⟩,
      ⟨L, hL, coverRightConvolution_rightInvariant hπ hFixed⟩⟩
    have hc : Continuous (g x).val :=
      ((isPlotSmooth_iff_contMDiff F G hs _).mp (g x).property).continuous
    have hxeq :
        (fun y : E => coverRightConvolution hπ h f (x * y)) =ᶠ[𝓝 (1 : E)]
          (fun y : E => (g x).val (infinite F G (π y))) := hg x
    have hx : ContinuousAt (fun y : E => coverRightConvolution hπ h f (x * y)) 1 :=
      (hc.comp ((infinite F G).continuous.comp hπ.isCoveringMap.continuous)).continuousAt.congr
        hxeq.symm
    have ht : Tendsto (fun z : E => x⁻¹ * z) (𝓝 x) (𝓝 1) :=
      (continuous_const.mul continuous_id).tendsto' x 1 (inv_mul_cancel x)
    simpa only [ContinuousAt, Function.comp_def, mul_inv_cancel_left, mul_one] using
      hx.tendsto.comp ht
  refine ⟨coverRightConvolution_integrable hπ hh.1.1 hh.2.1 hf, hSmooth, fun D => ?_⟩
  funext x
  rw [coverEnvelopingValue_of_slice hcalc hπ hSmooth D
    (IsArchimedeanSlice.of_eventually_apply_infinite (hg x)), hD]

end Langlands.Covering.CentralCover
