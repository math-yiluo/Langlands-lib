import Langlands.Analysis.UnitLineOrthogonalCoordinates
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Measure on a hyperplane parametrized along a line

Project along a unit vector `u` from its orthogonal complement onto the
hyperplane perpendicular to a unit vector `v`. The graph parametrization
carries transverse volume divided by `⟪v, u⟫` to volume on the hyperplane
when `⟪v, u⟫ > 0`.
-/

noncomputable section

open Filter MeasureTheory Set Submodule
open scoped RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Projection along `u` onto the hyperplane perpendicular to `v`, when
`u` has nonzero inner product with `v`. -/
def orthogonalProjectionAlong (v u : E) (h : ⟪v, u⟫ ≠ 0) : E →L[ℝ] (ℝ ∙ v)ᗮ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ⟨y - (⟪v, y⟫ / ⟪v, u⟫) • u, by
        rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right,
          div_mul_cancel₀ _ h, sub_self]⟩
      map_add' := fun x y => by
        apply Subtype.ext
        simp only [inner_add_right, add_div, add_smul, Submodule.coe_add]
        abel
      map_smul' := fun r y => by
        apply Subtype.ext
        simp only [real_inner_smul_right, mul_div_assoc, RingHom.id_apply, Submodule.coe_smul,
          smul_sub, smul_smul] }

theorem coe_orthogonalProjectionAlong (v u : E) (h : ⟪v, u⟫ ≠ 0) (y : E) :
    (orthogonalProjectionAlong v u h y : E) = y - (⟪v, y⟫ / ⟪v, u⟫) • u := rfl

variable [MeasurableSpace E] [BorelSpace E]

/-- For unit slicing and normal vectors, the parametrization of the
hyperplane as a graph carries transverse volume divided by the positive
normal slope to the intrinsic Euclidean volume of the hyperplane. -/
theorem measurePreserving_orthogonalProjectionAlong {v u : E}
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (hvu : 0 < ⟪v, u⟫) :
    MeasurePreserving (fun w : (ℝ ∙ u)ᗮ => orthogonalProjectionAlong v u hvu.ne' w)
      (ENNReal.ofReal (⟪v, u⟫⁻¹) • volume) volume := by
  let π := orthogonalProjectionAlong v u hvu.ne'
  let P (w : (ℝ ∙ u)ᗮ) := π (w : E)
  let F (y : E) := (π y, ⟪v, y⟫)
  have hP : Measurable P := π.continuous.measurable.comp measurable_subtype_coe
  have hF : Measurable F := π.continuous.measurable.prodMk (innerSL ℝ v).continuous.measurable
  have hπu : π u = 0 := by
    apply Subtype.ext
    simp [π, coe_orthogonalProjectionAlong, hvu.ne']
  have hπv (z : (ℝ ∙ v)ᗮ) : π z = z := by
    apply Subtype.ext
    simp [π, coe_orthogonalProjectionAlong, mem_orthogonal_singleton_iff_inner_right.mp z.property]
  let ρ := ENNReal.ofReal (⟪v, u⟫⁻¹)
  let μ := Measure.map P (volume : Measure (ℝ ∙ u)ᗮ)
  have hmapU : Measure.map F (volume : Measure E) =
      (Measure.map P (ρ • volume)).prod volume := by
    have hσ : MeasurePreserving P volume μ := ⟨hP, rfl⟩
    have hskew : MeasurePreserving
        (fun p : (ℝ ∙ u)ᗮ × ℝ => (P p.1, ⟪v, (p.1 : E)⟫ + ⟪v, u⟫ * p.2))
        (volume.prod volume) (μ.prod (ρ • volume)) := by
      refine hσ.skew_product (g := fun w s => ⟪v, (w : E)⟫ + ⟪v, u⟫ * s) ?_ ?_
      · exact (((innerSL ℝ v).continuous.measurable.comp measurable_subtype_coe).comp
          measurable_fst).add (measurable_const.mul measurable_snd)
      · refine Eventually.of_forall fun w => ?_
        rw [show (fun s : ℝ => ⟪v, (w : E)⟫ + ⟪v, u⟫ * s) =
            (⟪v, (w : E)⟫ + ·) ∘ (⟪v, u⟫ * ·) from rfl,
          ← Measure.map_map
            (show Measurable (fun s : ℝ => ⟪v, (w : E)⟫ + s) from
              measurable_const.add measurable_id)
            (show Measurable (fun s : ℝ => ⟪v, u⟫ * s) from
              measurable_const.mul measurable_id),
          Real.map_volume_mul_left hvu.ne', abs_of_pos (inv_pos.mpr hvu),
          Measure.map_smul _
            (show Measurable (fun s : ℝ => ⟪v, (w : E)⟫ + s) from
              measurable_const.add measurable_id).aemeasurable,
          map_add_left_eq_self]
    have hcomp : F ∘ unitLineCoordinates u hu =
        fun p : (ℝ ∙ u)ᗮ × ℝ => (P p.1, ⟪v, (p.1 : E)⟫ + ⟪v, u⟫ * p.2) := by
      funext p
      apply Prod.ext
      · simp [F, P, unitLineCoordinates_apply, hπu]
      · simp [F, unitLineCoordinates_apply, inner_add_right, real_inner_smul_right, mul_comm]
    have he := measurePreserving_unitLineCoordinates hu
    rw [← he.map_eq, Measure.map_map hF he.measurable, hcomp, hskew.map_eq,
      Measure.map_smul ρ hP.aemeasurable, Measure.prod_smul_left, Measure.prod_smul_right]
  have hmapV : Measure.map F (volume : Measure E) = (volume : Measure (ℝ ∙ v)ᗮ).prod volume := by
    have hskew : MeasurePreserving (fun p : ℝ × (ℝ ∙ v)ᗮ => (p.1, p.1 • π v + p.2))
        (volume.prod volume) (volume.prod volume) := by
      refine (MeasurePreserving.id volume).skew_product (g := fun r z => r • π v + z) ?_ ?_
      · exact (measurable_fst.smul measurable_const).add measurable_snd
      · exact Eventually.of_forall (fun r => map_add_left_eq_self volume (r • π v))
    have hshear : MeasurePreserving (fun p : (ℝ ∙ v)ᗮ × ℝ => (p.2 • π v + p.1, p.2))
        (volume.prod volume) (volume.prod volume) :=
      Measure.measurePreserving_swap.comp (hskew.comp Measure.measurePreserving_swap)
    have hcomp : F ∘ unitLineCoordinates v hv =
        fun p : (ℝ ∙ v)ᗮ × ℝ => (p.2 • π v + p.1, p.2) := by
      funext p
      apply Prod.ext
      · simp [F, unitLineCoordinates_apply, hπv, add_comm]
      · simp [F, unitLineCoordinates_apply, inner_add_right, real_inner_smul_right,
          mem_orthogonal_singleton_iff_inner_right.mp p.1.property, hv]
    have he := measurePreserving_unitLineCoordinates hv
    rw [← he.map_eq, Measure.map_map hF he.measurable, hcomp, hshear.map_eq]
  refine ⟨hP, Measure.ext fun s _ => ?_⟩
  have heq := congrArg (fun ν : Measure ((ℝ ∙ v)ᗮ × ℝ) => ν (s ×ˢ Icc (0 : ℝ) 1))
    (hmapU.symm.trans hmapV)
  simpa only [Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one] using heq

end Langlands.Analysis
