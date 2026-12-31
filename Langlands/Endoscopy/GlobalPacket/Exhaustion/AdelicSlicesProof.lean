import Langlands.Endoscopy.GlobalPacket.Exhaustion.AdelicSlices

/-! # Haar approximation across the local and complementary groups -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global.HeckeData

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

private def splitAtPlace (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] (v : Place F) :
    (PlaceGroupPoints F G v × awayKernel F G {v}) ≃ₜ* AdelicGroupPoints F G :=
  splitMulHomeomorph (atPlace F G v) (ofPlaceContinuous F G v) (awayKernel F G {v})
    (atPlace_ofPlace_same F G v)
    (by intro x; simp [mem_awayKernel]) (by
      intro x y
      change ofPlace F G v x * y.val = y.val * ofPlace F G v x
      apply ext_atPlace F G
      intro j
      rw [map_mul, map_mul]
      by_cases h : j = v
      · subst j
        rw [y.property v (Finset.mem_singleton_self v), mul_one, one_mul]
      · rw [atPlace_ofPlace_of_ne F G v j h, one_mul, mul_one])

theorem adelicSlices : AdelicSlicesStatement := by
  intro compact approx F _ _ G _ _ v f hf hc ε hε
  let e := splitAtPlace F G v
  let mloc : Measure (PlaceGroupPoints F G v) := Measure.haar
  let maway : Measure (awayKernel F G {v}) := Measure.haar
  let m := (mloc.prod maway).map e
  let c : ℝ := Measure.haarScalarFactor (Measure.haar : Measure (AdelicGroupPoints F G)) m
  have hc0 : 0 ≤ c := NNReal.coe_nonneg _
  have hpos : 0 < c + 1 := by positivity
  have hfc : HasCompactSupport (f ∘ e) := by
    apply HasCompactSupport.intro (hc.image e.symm.continuous)
    intro p hp
    by_contra hn
    exact hp ⟨e p, subset_tsupport f hn, e.symm_apply_apply p⟩
  obtain ⟨g, hg, hcont, hgs, herr⟩ := approx compact mloc maway (f ∘ e) (hf.comp e.continuous) hfc
    (ε / (c + 1)) (div_pos hε hpos)
  refine ⟨g ∘ e.symm, ?_, ?_⟩
  · clear hcont herr hgs
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨x, y, hxy⟩ := h
      apply Submodule.subset_span
      refine ⟨e (x,y), e (x,y), ?_⟩
      funext t
      have hs (a b : AdelicGroupPoints F G) :
          splice v a b = e ((e.symm a).1, (e.symm b).2) := rfl
      rw [Function.comp_apply, hxy, sliceProduct, hs, hs, e.symm_apply_apply, mul_comm]
      rfl
    | zero => exact Submodule.zero_mem _
    | add g k _ _ h k' => exact Submodule.add_mem _ h k'
    | smul a g _ h => exact Submodule.smul_mem _ a h
  · have hm : m.IsHaarMeasure := e.isHaarMeasure_map (mloc.prod maway)
    rw [Measure.isMulLeftInvariant_eq_smul Measure.haar m, integral_smul_nnreal_measure,
      NNReal.smul_def, smul_eq_mul]
    change c * (∫ p, ‖f p - (g ∘ e.symm) p‖ ∂(mloc.prod maway).map e) < ε
    rw [integral_map (show AEMeasurable e (mloc.prod maway) from
      e.continuous.measurable.aemeasurable) (show AEStronglyMeasurable
      (fun p => ‖f p - (g ∘ e.symm) p‖) m from
      (hf.sub (hcont.comp e.symm.continuous)).norm.aestronglyMeasurable)]
    simp only [Function.comp_apply, e.symm_apply_apply] at herr ⊢
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left herr.le hc0) ?_
    calc
      c * (ε / (c + 1)) < (c + 1) * (ε / (c + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hpos)
      _ = ε := mul_div_cancel₀ _ hpos.ne'

end Langlands.Endoscopy.GlobalPacket.Exhaustion
