import Langlands.GroupScheme.SectionTwistArrows
import Langlands.GroupScheme.SectionTwistPullbackProof

/-! # Coherent maps of balanced twists over parameter changes -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

open FppfTorsor FppfTorsor.TwistBaseChange
attribute [local instance] TwistBaseChange.action

namespace SectionTorsorTwist

section
variable {S : Scheme.{u}} (H : GroupScheme S) {X Y Z : Over S}

theorem along_id {P Q : Fiber H X} (a : P ⟶ (reindex H (𝟙 X)).obj Q)
    {V : Over X.left} (r : V ⟶ P.X) :
    along H (𝟙 X) (Q := Q) a r = (Over.mapId X.left).hom.app V ≫
      r ≫ (a ≫ (reindexId H X).hom.app Q).iso.hom := by
  apply Over.OverMorphism.ext
  change (r.left ≫ a.iso.hom.left) ≫ projection H (𝟙 X) Q =
    𝟙 _ ≫ r.left ≫ a.iso.hom.left ≫ (reindexIdHom H X Q).iso.hom.left
  rw [Category.id_comp, Category.assoc, reindexIdHom_left]

theorem along_comp (i : X ⟶ Y) (j : Y ⟶ Z) {P : Fiber H X} {Q : Fiber H Y} {L : Fiber H Z}
    (a : P ⟶ (reindex H i).obj Q) (a' : Q ⟶ (reindex H j).obj L)
    {V : Over X.left} (r : V ⟶ P.X) :
    along H j (Q := L) a' (along H i (Q := Q) a r) =
      (Over.mapComp i.left j.left).inv.app V ≫ along H (i ≫ j) (Q := L)
        (a ≫ (reindex H i).map a' ≫ (reindexComp H i j).hom.app L) r := by
  apply Over.OverMorphism.ext
  change (((r.left ≫ a.iso.hom.left) ≫ projection H i Q) ≫ a'.iso.hom.left) ≫ projection H j L =
    𝟙 _ ≫ (r.left ≫ a.iso.hom.left ≫ ((reindex H i).map a').iso.hom.left ≫
      (reindexCompHom H i j L).iso.hom.left) ≫ projection H (i ≫ j) L
  rw [Category.id_comp]
  simp only [Category.assoc, reindexComp_projection, reindex_map_projection_assoc]

end

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S} [b : ModObj G.X Z]
  {χ : Z ⟶ C} {ε : C ⟶ Z}
  {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}
  {X Y : Over C.left} {P : Fiber (fibreGroup b ε) X} {Q : Fiber (fibreGroup b ε) Y}
  {A : QuotientObject.Fiber G Z ((Over.map C.hom).obj X)}
  {B : QuotientObject.Fiber G Z ((Over.map C.hom).obj Y)}

/-- In the source fibre the arrow condition is the ordinary map condition
with the pulled-back target presentation. -/
theorem isArrow_iff_restrict (i : X ⟶ Y)
    (D : SectionTorsorTwist χ ε f (basePoint X) P A)
    (E : SectionTorsorTwist χ ε f (basePoint Y) Q B)
    (hb : OverParameter χ (𝟙 Z) (basePoint Y) B)
    (a : P ⟶ (reindex (fibreGroup b ε) i).obj Q)
    (v : A ⟶ (QuotientObject.reindex G Z ((Over.map C.hom).map i)).obj B)
    (w : D.B ⟶ (QuotientObject.reindex G Z ((Over.map C.hom).map i)).obj E.B) :
    D.IsArrow E i a v w ↔ D.IsMap (E.restrict i hb) a v w := by
  unfold IsArrow IsMap
  refine forall_congr' fun V => forall_congr' fun r => forall_congr' fun t => ?_
  change point i.left E.B.P.X V ((lift r t ≫ D.q) ≫ w.e.iso.hom) =
      lift (point i.left Q.X V (r ≫ a.iso.hom)) (point i.left B.P.X V (t ≫ v.e.iso.hom)) ≫ E.q ↔
    lift r t ≫ D.q ≫ w.e.iso.hom = lift (r ≫ a.iso.hom) (t ≫ v.e.iso.hom) ≫ binary i.left E.q
  rw [Category.assoc, ← point_binary, Equiv.apply_eq_iff_eq]

end SectionTorsorTwist

open SectionTorsorTwist

theorem sectionTwistArrows : SectionTwistArrowsStatement.{u} := by
  intro S G Z C b χ ε _ f hf J F R
  refine ⟨?_, ?_, ?_⟩
  · intro X Y i P Q A B ha hb D E a v
    exact (existsUnique_congr (isArrow_iff_restrict i D E hb a v)).mpr
      (sectionTorsorTwistMap χ ε f hf (basePoint X) ha (restrict_parameter i hb) D
        (E.restrict i hb) a v)
  · intro X P Q A B D E a v w
    unfold IsArrow IsMap
    refine forall_congr' fun V => forall_congr' fun r => forall_congr' fun t => ?_
    have hw := along_id G (X := F.obj X) (Q := E.B.P) w.e (lift r t ≫ D.q)
    have ha := along_id J (X := X) (Q := Q) a r
    have hv := along_id G (X := F.obj X) (Q := B.P) v.e t
    erw [hw, ha, hv, ← comp_lift, Category.assoc, Category.assoc, cancel_epi]
  · intro X Y W i j P Q L A B H D E M a a' v v' w w' hd he V r t
    apply (cancel_epi ((Over.mapComp i.left j.left).inv.app V)).mp
    have hw := along_comp G (F.map i) (F.map j) (L := M.B.P) w.e w'.e (lift r t ≫ D.q)
    have ha := along_comp J i j (L := L) a a' r
    have hv := along_comp G (F.map i) (F.map j) (L := H.P) v.e v'.e t
    refine hw.symm.trans ?_
    refine (congrArg (along G (F.map j) (Q := M.B.P) w'.e) (hd r t)).trans ?_
    refine (he _ _).trans ?_
    refine (congrArg₂ (fun x y => lift x y ≫ M.q) ha hv).trans ?_
    change lift (((Over.mapComp i.left j.left).inv.app V) ≫ _)
        (((Over.mapComp i.left j.left).inv.app V) ≫ _) ≫ M.q = _
    rw [← comp_lift, Category.assoc]
    rfl

end Langlands.GroupScheme.ActionStabilizer
