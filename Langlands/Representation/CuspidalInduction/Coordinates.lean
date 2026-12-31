import Langlands.Representation.CuspidalInduction.Consequences
import Langlands.Representation.CuspidalInduction.CoverOrbit

/-! Recover the separated summands for any orbit with bijective inclusion.
Thus the conclusions about every point in the assigned orbit are available
directly from the statements of both compact induction theorems. -/
noncomputable section
namespace CuspidalInduction
open Langlands Langlands.Induction MulAction
open scoped NNReal
variable {κ G X V : Type*} [Field κ] [Group G] [MulAction G X]
    [AddCommGroup V] [Module κ V] {π : Representation κ G V} {x : X}
    {W : Subrepresentation (π.comp (stabilizer G x).subtype)}

theorem orbit_ext (irr : π.IsIrreducible) {w : V} (nz : w ≠ 0)
    (f g : Module.End κ V) (eq : ∀ a, f (π a w) = g (π a w)) (v : V) : f v = g v := by
  have h : v ∈ Submodule.span κ (Set.range (fun a => π a w)) := by
    rw [span_range_orbit_eq_top irr nz]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨a,rfl⟩ := h; exact eq a
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ i j => rw [map_add,map_add,i,j]
  | smul _ _ _ i => rw [map_smul,map_smul,i]

variable [TopologicalSpace G] [IsTopologicalGroup G] {ho : IsOpen (stabilizer G x : Set G)}

open Classical in
theorem coordinate (sm : IsSmooth W.toRepresentation)
    (bij : Function.Bijective (inducedInclusion π _ ho W)) (y : X) :
    ∃ L : Module.End κ V, ∀ (h : G) (w : W.toSubmodule),
      L (π h w.val) = if h • x = y then π h w.val else 0 := by
  by_cases hy : ∃ g : G, g • x = y
  · obtain ⟨g,rfl⟩ := hy
    let H := stabilizer G x
    let e := (inducedInclusion π H ho W).ofBijective bij
    let val : CompactFunctions H W.toRepresentation →ₗ[κ] W.toSubmodule :=
      { toFun := fun f => eval H W.toRepresentation f.1 g⁻¹
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let L := (π g).comp (W.toSubmodule.subtype.comp (val.comp e.toLinearEquiv.symm.toLinearMap))
    refine ⟨L,fun h w => ?_⟩
    let u := unitFunction H ho W.toRepresentation sm w
    have hu : e u = w.val := cosetSum_comp_unitMap H ho π W.toRepresentation sm (inclusion π H W) w
    have he : e.symm (π h w.val) = compactInduced H W.toRepresentation h u := by
      apply e.toLinearEquiv.injective
      change e (e.symm _) = e _
      rw [e.apply_symm_apply]
      exact ((e.toIntertwiningMap.isIntertwining _ _ h u).trans (congrArg (π h) hu)).symm
    change π g (eval H W.toRepresentation (e.symm (π h w.val)).val g⁻¹).val = _
    rw [he,eval_compactInduced]
    unfold u
    rw [eval_unitFunction]
    by_cases hh : h • x = g • x
    · have hm : g⁻¹*h ∈ H := mem_stabilizer_iff.mpr (by rw [mul_smul,hh,inv_smul_smul])
      rw [dite_eq_left hm,ite_eq_left hh]
      change π g (π (g⁻¹*h) w.val) = _
      rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left]
    have hm : g⁻¹*h ∉ H := fun h' => hh (by
      have h'' := mem_stabilizer_iff.mp h'
      rw [mul_smul] at h''
      simpa only [smul_inv_smul] using congrArg (fun z => g • z) h'')
    rw [dite_eq_right hm,ite_eq_right hh]
    exact map_zero _
  exact ⟨0,fun h _ => (ite_eq_right (fun e => hy ⟨h,e⟩)).symm⟩

theorem coordinates (sm : IsSmooth π) (irr : π.IsIrreducible) (nz : W.toSubmodule ≠ ⊥)
    (bij : Function.Bijective (inducedInclusion π _ ho W)) :
    ∃ P : X → Module.End κ V, SeparatedFamily π P ∧ locus P = orbitOf π x W.toSubmodule := by
  classical
  choose P ep using coordinate (smooth_subspace sm W) bij
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have e (y : X) (g : G) : P y (π g w) = if g • x = y then π g w else 0 := ep y g ⟨w,hw⟩
  have s : SeparatedFamily π P := by
    constructor
    · intro g y
      apply orbit_ext irr nw ((P (g • y)).comp (π g)) ((π g).comp (P y))
      intro h
      simp only [LinearMap.comp_apply,e,← Module.End.mul_apply,← map_mul]
      have cancel : g • h • x = g • y ↔ h • x = y :=
        ⟨fun a => by simpa only [inv_smul_smul] using congrArg (fun t => g⁻¹ • t) a,
          fun a => by rw [a]⟩
      simp only [mul_smul,cancel]
      split <;> simp [map_mul]
    · intro y
      apply orbit_ext irr nw ((P y).comp (P y)) (P y)
      intro h
      simp only [LinearMap.comp_apply,e]
      split <;> simp [*]
    intro y z ne
    apply orbit_ext irr nw ((P y).comp (P z)) 0
    intro h
    simp only [LinearMap.comp_apply,e,LinearMap.zero_apply]
    split
    · next he => rw [e,he,ite_eq_right ne.symm]
    exact map_zero _
  have sep : Separates π x W.toSubmodule P := by
    constructor
    · intro g v hv
      exact (ep _ g ⟨v,hv⟩).trans (ite_eq_left rfl)
    intro y g v hv ne
    exact (ep y g ⟨v,hv⟩).trans (ite_eq_right ne)
  have ran := range_eq_of_separation sm irr ho W nz sep
  have hx := mt LinearMap.range_eq_bot.mpr (show (P x).range ≠ ⊥ by rw [ran]; exact nz)
  exact ⟨P,s,(s.locus_eq sm irr x hx ho).trans (congrArg (orbitOf π x) ran)⟩

end CuspidalInduction
