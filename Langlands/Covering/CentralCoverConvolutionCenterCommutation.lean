import Langlands.Covering.CentralCoverLeftIntegratedSlices
import Langlands.Covering.CentralCoverRightConvolutionDifferentiation

/-! # Central differentiation commutes with covering right convolution -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set
open scoped Classical CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- On a finite central covering of a connected reductive group, convolution by a
test kernel commutes with every central enveloping derivative on smooth functions. -/
def CoverConvolutionCenterCommutationStatement : Prop :=
  IsConnectedReductive G →
    ∀ (h f : E → ℂ), IsCoverTestFunction π h → ∀ hf : IsSmoothFunction π f,
      ∃ hconv : IsSmoothFunction π (coverRightConvolution hπ h f),
        ∀ z : AdelicEnvelopingCenter F G hsmooth,
          coverEnvelopingValue hcalc hconv z.val =
            coverRightConvolution hπ h (coverEnvelopingValue hcalc hf z.val)

theorem coverConvolutionCenterCommutation :
    CoverConvolutionCenterCommutationStatement hπ hsmooth hcalc := by
  intro hG h f hh hf
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  obtain ⟨hconv, _⟩ := (coverRightConvolutionDifferentiation d hsmooth hcalc hπ hh
    hf.1.locallyIntegrable).2
  refine ⟨hconv, fun z => funext fun x => ?_⟩
  let T := tsupport h
  have hTc : IsCompact T := hh.2.1.isCompact
  have hTm : MeasurableSet T := hTc.isClosed.measurableSet
  let : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  let measure := coverHaarMeasure hπ
  let ν := measure.comap (Subtype.val : T → E)
  let : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [(MeasurableEmbedding.subtype_coe hTm).comap_apply, image_univ, Subtype.range_coe]
    exact hTc.measure_lt_top⟩
  let a : C(T, E) := ⟨fun t => x * t.val, continuous_const.mul continuous_subtype_val⟩
  let w : C(T, ℂ) := ⟨fun t => h t.val, hh.1.1.comp continuous_subtype_val⟩
  let Df := coverEnvelopingValue hcalc hf z.val
  let b : C(T, ℂ) := ⟨fun t => Df (a t),
    (coverEnvelopingValue_smooth hcalc hπ hf z.val).1.comp a.continuous⟩
  obtain ⟨g, hg, hD⟩ := coverLeftIntegratedSlice_evaluation hπ hsmooth hcalc ν a w f hf
  have hleft (y : E) (p : E → ℂ) :
      (∫ t, w t * p (y * a t) ∂ν) = coverRightConvolution hπ h p (y * x) := by
    change (∫ t, h t.val * p (y * (x * t.val)) ∂ν) =
      ∫ t, h t * p ((y * x) * t) ∂measure
    simp only [← mul_assoc]
    rw [integral_subtype_comap hTm (fun t => h t * p (y * x * t))]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  let hrt := hconv.rightTranslate hπ x
  have hs : IsArchimedeanSlice π (fun y => coverRightConvolution hπ h f (y * x)) 1 g.val :=
    IsArchimedeanSlice.of_eventually_apply_infinite (by
      filter_upwards [hg] with y hy
      rw [one_mul, ← hleft y f, hy])
  calc
    _ = coverEnvelopingValue hcalc hrt z.val 1 :=
      (by rw [coverEnvelopingValue_rightTranslate_center hcalc hG hπ hconv, one_mul])
    _ = _ := coverEnvelopingValue_of_slice hcalc hπ hrt z.val hs
    _ = ∫ t, w t * b t ∂ν := hD z.val b fun t => by
      rw [coverEnvelopingValue_rightTranslate_center hcalc hG hπ hf, one_mul]
      rfl
    _ = coverRightConvolution hπ h Df x := by
      change (∫ t, w t * Df (a t) ∂ν) = _
      simpa only [one_mul] using hleft 1 Df

end Langlands.Covering.CentralCover
