import Langlands.Representation.Parahoric.Coefficients.Product

/-! # The left adjunction for a closed product -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Parahoric.Coefficients

open CategoryTheory SmoothRep Compact
universe u v

variable {k : Type v} [Field k] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- A generalized inverse of an equivariant map, obtained by splitting its image. -/
theorem exists_inner_inverse (hG : InvertibleProOrder k G) {X Y : S k G} (f : X ⟶ Y) :
    ∃ b : Y ⟶ X, f ≫ b ≫ f = f := by
  let p : X ⟶ SmoothRep.image f := ofHom
    { toLinearMap := (hom f).toLinearMap.rangeRestrict
      isIntertwining' g := LinearMap.ext fun x => Subtype.ext
        ((hom f).isIntertwining _ _ g x) }
  have hp : Function.Surjective (hom p) := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨i,hi⟩ := lift_map hG p hp (𝟙 _)
  obtain ⟨b,hb⟩ := extend_map hG (SmoothRep.imageι f) (Submodule.injective_subtype _) i
  refine ⟨b, hom_ext fun x => ?_⟩
  change hom f (hom b (hom (SmoothRep.imageι f) (hom p x))) = hom f x
  rw [hb]
  exact congrArg Subtype.val (hi (hom p x))

variable {L : Type u} [Group L] [TopologicalSpace L] {ι : L →* G}
  (D : Pair ι) (hG : InvertibleProOrder k G)
variable [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
  (hL : InvertibleProOrder k L)

include hL in
/-- Restriction detects equality of maps out of an induced representation. -/
theorem res_ext {M : S k L} {N : S k G} {f g : (ind D hG).obj M ⟶ N}
    (h : (res D hG).map f = (res D hG).map g) : f = g := by
  let a := ofHom (hom f - hom g)
  obtain ⟨b,hb⟩ := exists_inner_inverse hG a
  have hf : f ≫ b = g ≫ b := by
    apply ((rightAdj D hG hL).homEquiv _ M).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, (res D hG).map_comp,
      (res D hG).map_comp, h]
  apply hom_ext
  intro x
  have he := congrArg (fun u : (ind D hG).obj M ⟶ (ind D hG).obj M => hom u x) hf
  have hz : hom b (hom a x) = 0 := by
    change hom b (hom f x - hom g x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr he
  apply sub_eq_zero.mp
  change hom a x = 0
  have hax := congrArg (fun u : (ind D hG).obj M ⟶ N => hom u x) hb
  change hom a (hom b (hom a x)) = hom a x at hax
  rw [hz, map_zero] at hax
  exact hax.symm

/-- Restricting the right unit gives the inverse of the right counit. -/
theorem res_rightUnit (h : D.IsProduct) (N : S k G) :
    (res D hG).map ((rightAdj D hG hL).unit.app N) = (resIndIso D hG hL h).inv.app ((res D hG).obj N) := by
  apply (cancel_mono ((resIndIso D hG hL h).hom.app ((res D hG).obj N))).mp
  rw [Iso.inv_hom_id_app, resIndIso_hom]
  exact (rightAdj D hG hL).left_triangle_components N

private theorem exists_leftCounit (h : D.IsProduct) (N : S k G) :
    ∃ s : (ind D hG).obj ((res D hG).obj N) ⟶ N,
      (res D hG).map s = (resIndIso D hG hL h).hom.app ((res D hG).obj N) := by
  obtain ⟨s,hs⟩ := exists_inner_inverse hG ((rightAdj D hG hL).unit.app N)
  refine ⟨s, ?_⟩
  have he := congrArg (fun f => (res D hG).map f) hs
  rw [(res D hG).map_comp, (res D hG).map_comp, res_rightUnit D hG hL h] at he
  apply (cancel_epi ((resIndIso D hG hL h).inv.app ((res D hG).obj N))).mp
  rw [Iso.inv_hom_id_app]
  apply (cancel_mono ((resIndIso D hG hL h).inv.app ((res D hG).obj N))).mp
  rw [Category.assoc, Category.id_comp]
  exact he

/-- The unique equivariant map over the right counit on restriction. -/
def leftCounit (h : D.IsProduct) : (res D hG) ⋙ (ind D hG) ⟶ 𝟭 (S k G) where
  app N := (exists_leftCounit D hG hL h N).choose
  naturality {X Y} f := by
    apply res_ext D hG hL
    rw [(res D hG).map_comp, (res D hG).map_comp, (exists_leftCounit D hG hL h Y).choose_spec,
      (exists_leftCounit D hG hL h X).choose_spec]
    exact (resIndIso D hG hL h).hom.naturality ((res D hG).map f)

theorem res_leftCounit (h : D.IsProduct) (N : S k G) :
    (res D hG).map ((leftCounit D hG hL h).app N) = (resIndIso D hG hL h).hom.app ((res D hG).obj N) :=
  (exists_leftCounit D hG hL h N).choose_spec

private theorem left_triangle (h : D.IsProduct) (M : S k L) :
    (ind D hG).map ((resIndIso D hG hL h).inv.app M) ≫ (leftCounit D hG hL h).app ((ind D hG).obj M) = 𝟙 _ := by
  apply res_ext D hG hL
  rw [(res D hG).map_comp, res_leftCounit D hG hL, (res D hG).map_id]
  have he := (resIndIso D hG hL h).hom.naturality ((resIndIso D hG hL h).inv.app M)
  simp only [CategoryTheory.Functor.id_map, CategoryTheory.Functor.comp_map,
    CategoryTheory.Functor.id_obj, CategoryTheory.Functor.comp_obj] at he
  rw [he, Iso.hom_inv_id_app]
  rfl

/-- Parahoric induction is left adjoint to restriction for a genuine product. -/
def leftAdj (h : D.IsProduct) : (ind D hG) ⊣ (res D hG) where
  unit := (resIndIso D hG hL h).inv
  counit := leftCounit D hG hL h
  left_triangle_components := left_triangle D hG hL h
  right_triangle_components N := by
    rw [res_leftCounit D hG hL, Iso.inv_hom_id_app]
    rfl

theorem leftAdj_unit (h : D.IsProduct) : (leftAdj D hG hL h).unit = (resIndIso D hG hL h).inv := rfl

theorem leftAdj_unit_isIso (h : D.IsProduct) : IsIso (leftAdj D hG hL h).unit := by
  rw [leftAdj_unit]
  infer_instance

/-- The left counit splits the right unit. -/
theorem counit_unit (h : D.IsProduct) (N : S k G) :
    (leftAdj D hG hL h).counit.app N ≫ (rightAdj D hG hL).unit.app N = 𝟙 _ := by
  change (leftCounit D hG hL h).app N ≫ (rightAdj D hG hL).unit.app N = 𝟙 ((ind D hG).obj ((res D hG).obj N))
  apply res_ext D hG hL
  rw [(res D hG).map_comp, (res D hG).map_id, res_rightUnit D hG hL h, res_leftCounit D hG hL, Iso.hom_inv_id_app]
  rfl

end Langlands.Parahoric.Coefficients
