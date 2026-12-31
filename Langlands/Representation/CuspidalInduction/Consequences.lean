import Langlands.Representation.CuspidalInduction.FiberSum
import Langlands.Representation.CuspidalInduction.Naturality
import Langlands.Representation.CuspidalInduction.EndRestriction
import Langlands.Representation.CuspidalInduction.LeftSum

/-! Consequences of naturality for an actual final fiber. Automorphisms suffice
to prove stability under the full division algebra of endomorphisms. -/
noncomputable section
namespace CuspidalInduction.SeparatedFamily
open Langlands Langlands.Induction
universe u v w z uk
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {P : X → Module.End κ V} (s : SeparatedFamily π P)
    {x : X} (hi : π.IsIrreducible) (hx : P x ≠ 0)
    (natural : ∀ e : π.Equiv π, transport e (locus P) = locus P)

include hi hx natural in
theorem keeps (f : π.IntertwiningMap π) (w : (s.fiber x).toSubmodule) :
    f w.val ∈ (s.fiber x).toSubmodule := by
  rcases Representation.IsIrreducible.bijective_or_eq_zero f with h|h
  · let e := f.ofBijective h
    have hm : (x, (P x).range.map e.toLinearEquiv.toLinearMap) ∈ locus P := by
      rw [← natural e]
      exact ⟨(x,(P x).range),⟨hx,rfl⟩,rfl⟩
    have he : (P x).range.map e.toLinearEquiv.toLinearMap = (P x).range := hm.2
    exact he.le ⟨w.val,w.property,rfl⟩
  rw [h]
  exact Submodule.zero_mem _

variable [TopologicalSpace G] [IsTopologicalGroup G] (sm : IsSmooth π)
    (op : IsOpen (MulAction.stabilizer G x : Set G))

include hi hx sm op in
theorem fiber_bijective :
    Function.Bijective (inducedInclusion π (MulAction.stabilizer G x) op (s.fiber x)) :=
  inducedInclusion_bijective sm hi op _ (mt LinearMap.range_eq_bot.mp hx) (s.separates x)

include hi hx sm op in
theorem printed_bijective :
    Function.Bijective (LeftModel.sum (MulAction.stabilizer G x) (s.fiber x)) :=
  (LeftModel.bijective_iff _ op _ (smooth_subspace sm _)).mpr (s.fiber_bijective hi hx sm op)

include hi hx sm op in
theorem detects {Y : Type z} [AddCommGroup Y] [Module κ Y]
    (σ : Representation κ G Y) (hs : σ.IsIrreducible) :
    (∃ f : (s.fiber x).toRepresentation.IntertwiningMap
      (σ.comp (MulAction.stabilizer G x).subtype), f ≠ 0) ↔ Nonempty (π.Equiv σ) :=
  full_type hi hs op _ (mt LinearMap.range_eq_bot.mp hx) (smooth_subspace sm _)
    (s.fiber_bijective hi hx sm op)

include hi hx sm op natural in
theorem endomorphisms :
    ∃ e : ((s.fiber x).toRepresentation.IntertwiningMap (s.fiber x).toRepresentation) ≃ₐ[κ]
        (π.IntertwiningMap π),
      (∀ f g (w : (s.fiber x).toSubmodule), e f (π g w.val) = π g (f w).val) ∧
      ∀ f (w : (s.fiber x).toSubmodule), (e.symm f w).val = f w.val := by
  have bij := s.fiber_bijective hi hx sm op
  have nz : (s.fiber x).toSubmodule ≠ ⊥ := mt LinearMap.range_eq_bot.mp hx
  have hsm := smooth_subspace sm (s.fiber x)
  have inv := s.keeps hi hx natural
  exact ⟨InducingEnd.comparison bij hi nz hsm inv,
    InducingEnd.comparison_translate bij hi nz hsm inv, InducingEnd.comparison_symm bij hi nz hsm inv⟩

include hi hx sm op natural in
/-- Every map from a final fiber into the restriction of the ambient irreducible
has image in that very fiber, by extension along the inclusion sum. -/
theorem hom_mem (f : (s.fiber x).toRepresentation.IntertwiningMap
    (π.comp (MulAction.stabilizer G x).subtype)) (w : (s.fiber x).toSubmodule) :
    f w ∈ (s.fiber x).toSubmodule := by
  let H := MulAction.stabilizer G x
  let W := s.fiber x
  let e := (inducedInclusion π H op W).ofBijective (s.fiber_bijective hi hx sm op)
  let a := cosetSum H op π W.toRepresentation f
  let T := a.comp e.symm.toIntertwiningMap
  have hs := smooth_subspace sm W
  let u := unitMap H op W.toRepresentation hs w
  have eu : e u = w.val := cosetSum_comp_unitMap H op π W.toRepresentation hs (inclusion π H W) w
  have m : a (e.symm w.val) ∈ W.toSubmodule := s.keeps hi hx natural T w
  rw [← eu,e.symm_apply_apply] at m
  have au : a u = f w := cosetSum_comp_unitMap H op π W.toRepresentation hs f w
  exact au ▸ m

end CuspidalInduction.SeparatedFamily
