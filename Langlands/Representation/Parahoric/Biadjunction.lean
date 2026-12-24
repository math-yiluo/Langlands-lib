import Langlands.Representation.Parahoric.Product

/-! # Parahoric induction as a left adjoint -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Parahoric

open CategoryTheory SmoothRep
universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- A generalized inverse of an equivariant map, obtained by splitting its image. -/
theorem exists_inner_inverse {X Y : S G} (f : X ⟶ Y) :
    ∃ b : Y ⟶ X, f ≫ b ≫ f = f := by
  let p : X ⟶ SmoothRep.image f := ofHom
    { toLinearMap := (hom f).toLinearMap.rangeRestrict
      isIntertwining' g := LinearMap.ext fun x => Subtype.ext
        ((hom f).isIntertwining _ _ g x) }
  have hp : Function.Surjective (hom p) := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨i,hi⟩ := lift_map p hp (𝟙 _)
  obtain ⟨b,hb⟩ := extend_map (SmoothRep.imageι f) (Submodule.injective_subtype _) i
  refine ⟨b, hom_ext fun x => ?_⟩
  change hom f (hom b (hom (SmoothRep.imageι f) (hom p x))) = hom f x
  rw [hb]
  exact congrArg Subtype.val (hi (hom p x))

namespace Pair
variable {L : Type u} [Group L] [TopologicalSpace L] {ι : L →* G} (D : Pair ι)
  [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]

/-- Restriction detects equality of maps out of an induced representation. -/
theorem res_ext {M : S L} {N : S G} {f g : D.ind.obj M ⟶ N}
    (h : D.res.map f = D.res.map g) : f = g := by
  let a := ofHom (hom f - hom g)
  obtain ⟨b,hb⟩ := exists_inner_inverse a
  have hf : f ≫ b = g ≫ b := by
    apply (D.rightAdj.homEquiv _ M).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, D.res.map_comp,
      D.res.map_comp, h]
  apply hom_ext
  intro x
  have he := congrArg (fun u : D.ind.obj M ⟶ D.ind.obj M => hom u x) hf
  have hz : hom b (hom a x) = 0 := by
    change hom b (hom f x - hom g x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr he
  apply sub_eq_zero.mp
  change hom a x = 0
  have hax := congrArg (fun u : D.ind.obj M ⟶ N => hom u x) hb
  change hom a (hom b (hom a x)) = hom a x at hax
  rw [hz, map_zero] at hax
  exact hax.symm

/-- Restricting the right unit gives the inverse of the right counit. -/
theorem res_rightUnit (h : D.IsProduct) (N : S G) :
    D.res.map (D.rightAdj.unit.app N) = (D.resIndIso h).inv.app (D.res.obj N) := by
  apply (cancel_mono ((D.resIndIso h).hom.app (D.res.obj N))).mp
  rw [Iso.inv_hom_id_app, resIndIso_hom]
  exact D.rightAdj.left_triangle_components N

private theorem exists_leftCounit (h : D.IsProduct) (N : S G) :
    ∃ s : D.ind.obj (D.res.obj N) ⟶ N,
      D.res.map s = (D.resIndIso h).hom.app (D.res.obj N) := by
  obtain ⟨s,hs⟩ := exists_inner_inverse (D.rightAdj.unit.app N)
  refine ⟨s, ?_⟩
  have he := congrArg (fun f => D.res.map f) hs
  rw [D.res.map_comp, D.res.map_comp, res_rightUnit _ h] at he
  apply (cancel_epi ((D.resIndIso h).inv.app (D.res.obj N))).mp
  rw [Iso.inv_hom_id_app]
  apply (cancel_mono ((D.resIndIso h).inv.app (D.res.obj N))).mp
  rw [Category.assoc, Category.id_comp]
  exact he

/-- The unique equivariant map over the right counit on restriction. -/
def leftCounit (h : D.IsProduct) : D.res ⋙ D.ind ⟶ 𝟭 (S G) where
  app N := (D.exists_leftCounit h N).choose
  naturality {X Y} f := by
    apply D.res_ext
    rw [D.res.map_comp, D.res.map_comp, (D.exists_leftCounit h Y).choose_spec,
      (D.exists_leftCounit h X).choose_spec]
    exact (D.resIndIso h).hom.naturality (D.res.map f)

theorem res_leftCounit (h : D.IsProduct) (N : S G) :
    D.res.map ((D.leftCounit h).app N) = (D.resIndIso h).hom.app (D.res.obj N) :=
  (D.exists_leftCounit h N).choose_spec

private theorem left_triangle (h : D.IsProduct) (M : S L) :
    D.ind.map ((D.resIndIso h).inv.app M) ≫ (D.leftCounit h).app (D.ind.obj M) = 𝟙 _ := by
  apply D.res_ext
  rw [D.res.map_comp, D.res_leftCounit, D.res.map_id]
  have he := (D.resIndIso h).hom.naturality ((D.resIndIso h).inv.app M)
  simp only [CategoryTheory.Functor.id_map, CategoryTheory.Functor.comp_map,
    CategoryTheory.Functor.id_obj, CategoryTheory.Functor.comp_obj] at he
  rw [he, Iso.hom_inv_id_app]
  rfl

/-- Parahoric induction is left adjoint to restriction for a genuine product. -/
def leftAdj (h : D.IsProduct) : D.ind ⊣ D.res where
  unit := (D.resIndIso h).inv
  counit := D.leftCounit h
  left_triangle_components := D.left_triangle h
  right_triangle_components N := by
    rw [D.res_leftCounit, Iso.inv_hom_id_app]
    rfl

theorem leftAdj_unit (h : D.IsProduct) : (D.leftAdj h).unit = (D.resIndIso h).inv := rfl

theorem leftAdj_unit_isIso (h : D.IsProduct) : IsIso (D.leftAdj h).unit := by
  rw [leftAdj_unit]
  infer_instance

/-- The left counit splits the right unit. -/
theorem counit_unit (h : D.IsProduct) (N : S G) :
    (D.leftAdj h).counit.app N ≫ D.rightAdj.unit.app N = 𝟙 _ := by
  change (D.leftCounit h).app N ≫ D.rightAdj.unit.app N = 𝟙 (D.ind.obj (D.res.obj N))
  apply D.res_ext
  rw [D.res.map_comp, D.res.map_id, D.res_rightUnit h, D.res_leftCounit, Iso.hom_inv_id_app]
  rfl

end Pair
end Langlands.Parahoric
