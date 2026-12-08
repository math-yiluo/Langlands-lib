import Langlands.Covering.CentralCoverEnvelopingAction
import Langlands.Covering.CentralCoverLocalFinitenessStatement

/-! # Archimedean derivatives of covering convolution kernels -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {h : E → ℂ}
  {d : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}

/-- Inversion interchanges the left and right finite levels of a covering test function. -/
theorem coverTestFunction_inv (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hπ : IsFiniteCentralCovering π) (hh : IsCoverTestFunction π h) :
    IsCoverTestFunction π (fun e => h e⁻¹) := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  obtain ⟨R, hR, hRight⟩ := hh.1.2.2
  obtain ⟨L, hL, hLeft⟩ := hh.2.2
  refine ⟨⟨hh.1.1.comp continuous_inv, ?_, ⟨L, hL, ?_⟩⟩,
    hh.2.1.comp_homeomorph (Homeomorph.inv E), ⟨R, hR, ?_⟩⟩
  · intro e
    obtain ⟨s, hs⟩ := hh.1.2.1 e⁻¹
    let b := infinite F G (π e)
    let t : InfinitePlotSmoothFunctions F G :=
      ⟨fun a => s.val (b * a⁻¹ * b⁻¹), (isPlotSmooth_iff_contMDiff F G hsmooth _).mpr
        (((isPlotSmooth_iff_contMDiff F G hsmooth s.val).mp s.property).comp
          ((contMDiff_const.mul contMDiff_id.inv).mul contMDiff_const))⟩
    refine ⟨t, IsArchimedeanSlice.of_eventually_apply_infinite ?_⟩
    have hconj : Tendsto (fun y : E => e * y⁻¹ * e⁻¹) (𝓝 1) (𝓝 1) :=
      ((continuous_const.mul continuous_inv).mul continuous_const).tendsto' 1 1 (by simp)
    filter_upwards [hconj (hs.eventually_apply_infinite hπ hR hRight)] with y hy
    change h (e⁻¹ * (e * y⁻¹ * e⁻¹)) = s.val (infinite F G (π (e * y⁻¹ * e⁻¹))) at hy
    simpa only [t, b, mul_inv_rev, inv_mul_cancel_left, map_mul, map_inv, mul_assoc] using hy
  · intro l hl e
    simpa only [mul_inv_rev] using hLeft l⁻¹ (L.inv_mem hl) e⁻¹
  · intro r hr e
    simpa only [mul_inv_rev] using hRight r⁻¹ (R.inv_mem hr) e⁻¹

/-- The enveloping derivative vanishes wherever the smooth function is locally zero. -/
theorem coverEnvelopingValue_tsupport_subset (hπ : IsFiniteCentralCovering π)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (hh : IsSmoothFunction π h)
    (D : AdelicEnvelopingAlgebra F G hsmooth) :
    tsupport (coverEnvelopingValue hcalc hh D) ⊆ tsupport h := by
  refine closure_minimal ?_ (isClosed_tsupport h)
  intro e he
  by_contra heh
  have ht : Tendsto (fun y : E => e * y) (𝓝 1) (𝓝 e) :=
    (continuous_const.mul continuous_id).tendsto' 1 e (mul_one e)
  have hzero : IsArchimedeanSlice π h e (0 : InfinitePlotSmoothFunctions F G).val :=
    IsArchimedeanSlice.of_eventually_apply_infinite (by
      filter_upwards [ht ((isClosed_tsupport h).isOpen_compl.mem_nhds heh)] with y hy
      exact image_eq_zero_of_notMem_tsupport hy)
  apply he
  rw [coverEnvelopingValue_of_slice hcalc hπ hh D hzero, map_zero]
  rfl

private theorem coverTestFunction_enveloping (hπ : IsFiniteCentralCovering π)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (hh : IsCoverTestFunction π h) (D : AdelicEnvelopingAlgebra F G hsmooth) :
    IsCoverTestFunction π (coverEnvelopingValue hcalc hh.1 D) := by
  obtain ⟨L, hL, hLeft⟩ := hh.2.2
  refine ⟨coverEnvelopingValue_smooth hcalc hπ hh.1 D,
    hh.2.1.of_isClosed_subset (isClosed_tsupport _)
      (coverEnvelopingValue_tsupport_subset hπ hcalc hh.1 D),
    ⟨L, hL, ?_⟩⟩
  intro l hl e
  simpa only [one_mul] using coverEnvelopingValue_left_covariant hcalc hπ hh.1 D l 1
    (fun z => by rw [hLeft l hl, one_mul]) e

/-- The kernel obtained by differentiating \(h(x^{-1})\) and inverting the argument again. -/
def coverConvolutionKernelDerivative (hπ : IsFiniteCentralCovering π)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (hh : IsCoverTestFunction π h) (D : AdelicEnvelopingAlgebra F G hsmooth) (e : E) : ℂ :=
  coverEnvelopingValue hcalc (coverTestFunction_inv (hsmooth := hsmooth) hπ hh).1 D e⁻¹

/-- Every archimedean derivative kernel is a test function supported in the original support. -/
def CoverConvolutionKernelDerivativeStatement : Prop :=
  ∀ (d : ℕ) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (hπ : IsFiniteCentralCovering π)
    (hh : IsCoverTestFunction π h) (D : AdelicEnvelopingAlgebra F G hsmooth),
    IsCoverTestFunction π (coverConvolutionKernelDerivative hπ hcalc hh D) ∧
      tsupport (coverConvolutionKernelDerivative hπ hcalc hh D) ⊆ tsupport h

theorem coverConvolutionKernelDerivative_testFunction :
    CoverConvolutionKernelDerivativeStatement (π := π) (h := h) := by
  intro d hs hcalc hπ hh D
  have hi := coverTestFunction_inv (hsmooth := hs) hπ hh
  refine ⟨coverTestFunction_inv (hsmooth := hs) hπ (coverTestFunction_enveloping hπ hcalc hi D), ?_⟩
  change tsupport (coverEnvelopingValue hcalc hi.1 D ∘ (Homeomorph.inv E)) ⊆ tsupport h
  have hsub :
      tsupport (coverEnvelopingValue hcalc hi.1 D) ⊆ tsupport (h ∘ (Homeomorph.inv E)) :=
    coverEnvelopingValue_tsupport_subset hπ hcalc hi.1 D
  rw [tsupport_comp_eq_preimage] at hsub ⊢
  intro e he
  have hinv := hsub he
  simpa only [Set.mem_preimage, Homeomorph.coe_inv, inv_inv] using hinv

end Langlands.Covering.CentralCover
