import Langlands.Ngo.Hitchin.PicardComponentsIso

/-! # Transport of Picard components along a curve isomorphism -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin
namespace PicardTransport

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Composition
variable {X Y Z : Scheme.{u}} {G : GroupScheme X} {H : GroupScheme Y} {J : GroupScheme Z}

/-- The underlying map from the new group to the old group. -/
private def project (b : X ⟶ Y) (i : (baseChange b).obj H ≅ G) : G.X.left ⟶ H.X.left :=
  i.inv.hom.hom.left ≫ pullback.fst H.X.hom b

private lemma project_over (b : X ⟶ Y) (i : (baseChange b).obj H ≅ G) :
    project b i ≫ H.X.hom = G.X.hom ≫ b := by
  rw [project, Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ b) (Over.w i.inv.hom.hom)

private lemma project_ext (b : X ⟶ Y) {i j : (baseChange b).obj H ≅ G}
    (h : project b i = project b j) : i = j := by
  suffices i.symm = j.symm from congrArg Iso.symm this
  apply Iso.ext
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact h
  · exact (Over.w _).trans (Over.w _).symm

@[reassoc] private lemma map_fst (b : X ⟶ Y) {A B : GroupScheme Y} (f : A ⟶ B) :
    ((baseChange b).map f).hom.hom.left ≫ pullback.fst B.X.hom b =
      pullback.fst A.X.hom b ≫ f.hom.hom.left :=
  pullback.lift_fst _ _ _

variable (f : Y ⟶ Z) (b : X ⟶ Y) (r : X ⟶ Z) (h : b ≫ f = r)
  (i : (baseChange f).obj J ≅ H) (j : (baseChange b).obj H ≅ G)

private def composite : (baseChange r).obj J ≅ G :=
  (Descent.pullbackComparison f b r h J).symm ≪≫ (baseChange b).mapIso i ≪≫ j

private lemma project_composite :
    project r (composite f b r h i j) = project b j ≫ project f i := by
  simp only [project, composite, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    Grp.comp_hom_hom, Over.comp_left, Category.assoc, Descent.pullbackComparison_hom_fst,
    map_fst_assoc]

/-- Combine two transports using the pullback comparison on torsors. -/
private def transportComp (P : FppfTorsor J) :
    ((((P.pullback f).changeGroup i).pullback b).changeGroup j) ⟶
      (P.pullback r).changeGroup (composite f b r h i j) := by
  let c := Descent.pullbackComparison f b r h J
  let d := composite f b r h i j
  let A := (P.pullback f).pullback b
  refine (((P.pullback f).changeGroupPullback i b).changeGroup j) ≫
    A.changeGroupTrans ((baseChange b).mapIso i) j ≫ ?_
  have hd : (baseChange b).mapIso i ≪≫ j = c ≪≫ d := by
    apply Iso.ext
    simp [c, d, composite]
  rw [hd]
  exact (A.changeGroupTrans c d).symm ≫ (P.pullbackComparison f b r h).changeGroup d

end Composition

section Sections
variable {X Y U V : Scheme.{u}} {G : GroupScheme X} {H : GroupScheme Y}

/-- Identify the group restricted along a section with the original group. -/
private def atSection (p : U ⟶ X) (s : X ⟶ U) (h : s ≫ p = 𝟙 X) (G : GroupScheme X) :
    (baseChange s).obj ((baseChange p).obj G) ≅ G :=
  Descent.pullbackComparison p s _ h G ≪≫ baseChangeIdIso G

private lemma project_atSection (p : U ⟶ X) (s : X ⟶ U) (h : s ≫ p = 𝟙 X)
    (G : GroupScheme X) :
    project s (atSection p s h G) ≫ pullback.fst G.X.hom p = 𝟙 _ := by
  simp only [project, atSection, Iso.trans_inv, Grp.comp_hom_hom, Over.comp_left,
    Category.assoc, Descent.pullbackComparison_inv_fst]
  rw [← baseChangeIdIso_hom_left]
  change ((baseChangeIdIso G).inv ≫ (baseChangeIdIso G).hom).hom.hom.left = _
  simp

variable (p : U ⟶ X) (q : V ⟶ Y) (a : U ⟶ V) (b : X ⟶ Y)
  (h : a ≫ q = p ≫ b) (i : (baseChange b).obj H ≅ G)

/-- Pull the group identification across a commutative square. -/
private def across : (baseChange a).obj ((baseChange q).obj H) ≅ (baseChange p).obj G :=
  Descent.pullbackComparison q a _ h H ≪≫
    (Descent.pullbackComparison b p _ rfl H).symm ≪≫ (baseChange p).mapIso i

private lemma project_across :
    project a (across p q a b h i) ≫ pullback.fst H.X.hom q =
      pullback.fst G.X.hom p ≫ project b i := by
  simp only [project, across, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    Grp.comp_hom_hom, Over.comp_left, Category.assoc, Descent.pullbackComparison_inv_fst,
    Descent.pullbackComparison_hom_fst, map_fst_assoc]

variable (s : X ⟶ U) (t : Y ⟶ V) (hs : s ≫ p = 𝟙 X) (ht : t ≫ q = 𝟙 Y)
  (w : s ≫ a = b ≫ t)

/-- The two routes from the family over `V` to the section over `X` use the
same group isomorphism after comparison with the single pullback. -/
private lemma section_composite :
    composite a s _ w (across p q a b h i) (atSection p s hs G) =
      composite t b _ rfl (atSection q t ht H) i := by
  apply project_ext
  apply pullback.hom_ext
  · rw [project_composite, project_composite, Category.assoc, project_across,
      ← Category.assoc, project_atSection, Category.id_comp, Category.assoc,
      project_atSection, Category.comp_id]
  · exact (project_over _ _).trans (project_over _ _).symm

end Sections

variable {K : Type u} [Field K] {X Y S : Over (Spec (CommRingCat.of K))}
  (b : X ⟶ Y) (G : CommGroupScheme X.left) (H : CommGroupScheme Y.left)
  (i : (baseChange b.left).obj H.toGrp ≅ G.toGrp)

private def familyMap (S : Over (Spec (CommRingCat.of K))) :
    (family X S).left ⟶ (family Y S).left :=
  pullback.lift (pullback.fst S.hom X.hom) (pullback.snd S.hom X.hom ≫ b.left)
    (by rw [Category.assoc, Over.w, pullback.condition])

private lemma familyMap_proj (S : Over (Spec (CommRingCat.of K))) :
    familyMap b S ≫ (family Y S).hom = (family X S).hom ≫ b.left :=
  pullback.lift_snd _ _ _

private lemma familyMap_section (r : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ S) :
    (parameterFiber X r).left ≫ familyMap b S = b.left ≫ (parameterFiber Y r).left := by
  apply pullback.hom_ext <;> simp [familyMap, parameterFiber]

private def pullFamily (P : FppfTorsor.Fiber H.toGrp (family Y S)) :
    FppfTorsor.Fiber G.toGrp (family X S) :=
  (P.pullback (familyMap b S)).changeGroup
    (across _ _ _ _ (familyMap_proj b S) i)

/-- Taking the fibre commutes with transport along the curve map. -/
private def fiberHom (r : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ S)
    (P : FppfTorsor.Fiber H.toGrp (family Y S)) :
    (((picardFiber Y H r).obj P).pullback b.left).changeGroup i ⟶
      (picardFiber X G r).obj (pullFamily b G H i P) := by
  let s := parameterFiber X r
  let t := parameterFiber Y r
  let A := pullFamily b G H i P
  let u := (P.pullback t.left).changeGroupTrans (FppfTorsor.groupComparison H.toGrp t)
    (baseChangeIdIso H.toGrp)
  let v := (A.pullback s.left).changeGroupTrans (FppfTorsor.groupComparison G.toGrp s)
    (baseChangeIdIso G.toGrp)
  let e := across _ _ _ _ (familyMap_proj b S) i
  refine ((u.pullback b.left).changeGroup i) ≫
    transportComp t.left b.left _ rfl (atSection _ _ (Over.w t) H.toGrp) i P ≫ ?_
  rw [← section_composite _ _ _ _ (familyMap_proj b S) i s.left t.left
    (Over.w s) (Over.w t) (familyMap_section b r)]
  exact FppfTorsor.Hom.symm (transportComp _ _ _ (familyMap_section b r) e
    (atSection _ _ (Over.w s) G.toGrp) P) ≫ v.symm

private def onComponents : picardComponents Y H → picardComponents X G :=
  Quot.lift (fun P : FppfTorsor H.toGrp => picardClass X G ((P.pullback b.left).changeGroup i))
    (by
      intro P Q h
      cases h with
      | iso e => exact picardClass_hom X G ((e.hom.pullback b.left).changeGroup i)
      | family s t A =>
        exact (picardClass_hom X G (fiberHom b G H i s A)).trans <|
          (picardClass_family X G s t (pullFamily b G H i A)).trans
            (picardClass_hom X G (fiberHom b G H i t A)).symm)

private lemma onComponents_class (P : FppfTorsor H.toGrp) :
    onComponents b G H i (picardClass Y H P) =
      picardClass X G ((P.pullback b.left).changeGroup i) := rfl

private lemma onComponents_add [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (p q : picardComponents Y H) :
    onComponents b G H i (p + q) = onComponents b G H i p + onComponents b G H i q := by
  obtain ⟨P, rfl⟩ := picardClass_surjective Y H p
  obtain ⟨Q, rfl⟩ := picardClass_surjective Y H q
  let D := picardProduct Y H P Q
  rw [← picardClass_product Y H D, onComponents_class, onComponents_class, onComponents_class]
  exact picardClass_product X G ((D.pullback b.left).changeGroup i)

/-- Transport in the reverse direction with the inverse identification of
structure groups, pulled back along the inverse curve isomorphism. -/
private lemma exists_leftInverse (e : X ≅ Y) (d : (baseChange e.hom.left).obj H.toGrp ≅ G.toGrp) :
    ∃ j : (baseChange e.inv.left).obj G.toGrp ≅ H.toGrp,
      Function.LeftInverse (onComponents e.inv H G j) (onComponents e.hom G H d) := by
  have h : e.inv.left ≫ e.hom.left = 𝟙 Y.left := congrArg CommaMorphism.left e.inv_hom_id
  let j := ((baseChange e.inv.left).mapIso d).symm ≪≫ atSection _ _ h H.toGrp
  have hj : composite _ _ _ h d j = baseChangeIdIso H.toGrp := by
    apply Iso.ext
    simp [composite, j, atSection]
  refine ⟨j, fun q => ?_⟩
  obtain ⟨P, rfl⟩ := picardClass_surjective Y H q
  rw [onComponents_class, onComponents_class]
  refine (picardClass_hom Y H (transportComp _ _ _ h d j P)).trans ?_
  rw [hj]
  exact picardClass_hom Y H P.pullbackId

end PicardTransport

open PicardTransport

/-- Pullback and transport of the action identify Picard components, compatibly
with contracted product addition for affine group schemes. -/
theorem picardComponentsIso : PicardComponentsIsoStatement.{u} := by
  intro K _ X Y b G H i
  obtain ⟨j, hj⟩ := exists_leftInverse G H b i
  obtain ⟨_, hk⟩ := exists_leftInverse H G b.symm j
  let e : picardComponents Y H ≃ picardComponents X G :=
    { toFun := onComponents b.hom G H i
      invFun := onComponents b.inv H G j
      left_inv := hj
      right_inv := fun p => hk.injective (hj (onComponents b.inv H G j p)) }
  exact ⟨e, onComponents_class b.hom G H i, fun p q => onComponents_add b.hom G H i p q⟩

end Langlands.Ngo.Hitchin
