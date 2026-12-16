import Langlands.Analysis.FiniteRadialSpanStatement
import Langlands.Analysis.RadialMajorantProof

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory
namespace Langlands.Analysis

/-- Use evaluations on the radial span as the vectors in the compactness criterion. -/
theorem finiteRadialSpan : FiniteRadialSpanStatement := by
  classical
  intro Q _ _ ν _ R I G _ _ _ c r t S hS ht hc hfin hb
  let p (z : I × G) := fun a => c z.1 a z.2
  let V := Submodule.span ℂ (Set.range p)
  have : FiniteDimensional ℂ V := hfin
  let E := Fin (Module.finrank ℂ V) → ℂ
  let e : V ≃ₗ[ℂ] E := (Module.finBasis ℂ V).equivFun
  let a (i : I) (y : G) : V := ⟨p (i,y), Submodule.subset_span ⟨_, rfl⟩⟩
  let v (i : I) (y : G) := e (a i y)
  have hv (i) : Continuous (v i) := by
    have ha : Continuous (a i) :=
      (continuous_pi fun b => hc i b).subtype_mk _
    exact e.toLinearMap.continuous_of_finiteDimensional.comp ha
  let w (x : Q) : E →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.proj (R := ℂ) (φ := fun _ : R => ℂ) (r x)).comp (V.subtype.comp e.symm.toLinearMap))
  have hw (x i y) : w x (v i y) = c i (r x) y := by
    change (e.symm (e (a i y))).val (r x) = _
    rw [e.symm_apply_apply]
  have hsep (l : E →L[ℂ] ℂ) (hl : l ≠ 0) : ∃ i y, l (v i y) ≠ 0 := by
    by_contra! h
    apply hl
    ext z
    obtain ⟨⟨u, hu⟩, rfl⟩ := e.surjective z
    change l (e ⟨u, hu⟩) = 0
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨i, y⟩, rfl⟩ := hx
      exact h i y
    | zero => exact (map_zero (l.toLinearMap.comp e.toLinearMap))
    | add x y hx hy hx' hy' =>
      change l (e ((⟨x,hx⟩ : V) + ⟨y,hy⟩)) = 0
      rw [map_add, map_add, hx', hy', add_zero]
    | smul b x hx hx' =>
      change l (e (b • (⟨x,hx⟩ : V))) = 0
      rw [map_smul, map_smul, hx', smul_zero]
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨g, hg, hi, hdom⟩ := radialMajorant Q ν S (E →L[ℂ] ℂ) (fun x => ⟨t x, ht x⟩) w (by
    intro k l hl
    obtain ⟨i, y, hy⟩ := hsep l hl
    let u := k.val⁻¹ * y
    let s := fun b : S => ContinuousLinearMap.apply ℂ ℂ (v i (b.val * u))
    have hs : Continuous s := (ContinuousLinearMap.apply ℂ ℂ).continuous.comp
      ((hv i).comp (continuous_subtype_val.mul continuous_const))
    obtain ⟨f,b,hf,hm,hb'⟩ := hb i u
    refine ⟨s, hs, ?_, f, b, hf, hm, fun x => ?_⟩
    · change l (v i (k.val * (k.val⁻¹ * y))) ≠ 0
      rwa [mul_inv_cancel_left]
    · change ‖w x (v i (t x * u))‖ ≤ _
      rw [hw]
      exact hb' x)
  refine ⟨g, hg, hi, fun x => (le_add_of_nonneg_right (norm_nonneg _)).trans (hdom x), ?_⟩
  intro i T hT
  obtain ⟨B, hB⟩ := hT.exists_bound_of_continuousOn (hv i).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x y hy => ?_⟩
  rw [← hw, mul_comm]
  exact ((w x).le_opNorm _).trans (mul_le_mul
    ((le_add_of_nonneg_left zero_le_one).trans (hdom x))
    ((hB y hy).trans (le_max_left _ _)) (norm_nonneg _) ((norm_nonneg _).trans
      ((le_add_of_nonneg_left zero_le_one).trans (hdom x))))

end Langlands.Analysis
