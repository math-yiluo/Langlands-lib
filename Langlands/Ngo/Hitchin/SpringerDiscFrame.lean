import Langlands.Ngo.Hitchin.FrameTestIso
import Langlands.Ngo.Hitchin.PicardFrameComponent

/-! # Reading a modification in different disc and puncture coordinates -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open DiscFrames DiscLoop

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {S : Scheme.{u}} {G : GroupScheme S} {U D K D' K' : Over S}
  (i : K ⟶ U) (j : K ⟶ D) (j' : K' ⟶ D')

section Transition
variable {I : Fiber G U} (s : Over.mk i.left ⟶ I.X)

local notation "Mods" => StructuredArrow (Functor.obj (reindex G i) I) (reindex G j)

/-- Evaluate the transition on a point of the open torsor over the overlap. -/
def transitionFrame : Mods ⥤ FramedTorsor.Fiber G D (Over.mk j.left) where
  obj M := ⟨M.right, torsorPoint i j M s⟩
  map a := ⟨a.right, torsorPoint_map i j a s⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The point recovers the transition, including the arrow condition. -/
def transitionEquivalence : Mods ≌ FramedTorsor.Fiber G D (Over.mk j.left) := by
  let F := transitionFrame i j (I := I) s
  have : F.Full := ⟨by
    intro M N a
    refine ⟨StructuredArrow.homMk a.torsorMap ?_, FramedTorsor.Hom.ext rfl⟩
    apply (transitionEquiv i j (I := I) N.right s).injective
    rw [transitionEquiv_apply, transitionEquiv_apply, through_map]
    exact a.comm⟩
  have : F.Faithful := ⟨fun {_ _} {_ _} h =>
    StructuredArrow.hom_ext _ _ (congrArg FramedTorsor.Hom.torsorMap h)⟩
  have : F.EssSurj := ⟨by
    rintro ⟨P, p⟩
    obtain ⟨a, ha⟩ := (transitionEquiv i j (I := I) P s).surjective p
    rw [transitionEquiv_apply] at ha
    exact ⟨StructuredArrow.mk (Y := P) a, ⟨eqToIso (congrArg (FramedTorsor.mk P) ha)⟩⟩⟩
  have : F.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  exact F.asEquivalence

end Transition

section Square
variable (d : D' ≅ D) (v : K' ≅ K) (h : v.hom ≫ j = j' ≫ d.hom)

private lemma reverse_square :
    v.hom ≫ j = j' ≫ d.hom → v.inv ≫ j' = j ≫ d.inv := by
  intro e
  rw [← cancel_epi v.hom, Iso.hom_inv_id_assoc, ← Category.assoc, e, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- A simultaneous change of the disc and the domain of its framing. -/
def changeDisc (G : GroupScheme S) :
    FramedTorsor.Fiber G D (Over.mk j.left) ≌ FramedTorsor.Fiber G D' (Over.mk j'.left) := by
  let a := congrArg Over.Hom.left h
  let b := congrArg Over.Hom.left (reverse_square j j' d v h)
  let F := FramedTorsor.restrict G (A := Over.mk j'.left) (B := Over.mk j.left)
    d.hom v.hom.left a
  let R := FramedTorsor.restrict G (A := Over.mk j.left) (B := Over.mk j'.left)
    d.inv v.inv.left b
  have : F.IsEquivalence := by
    refine Functor.IsEquivalence.mk' R ?_ ?_
    · exact (FramedTorsor.restrictCompIso G (A := Over.mk j.left) (B := Over.mk j'.left)
        (C := Over.mk j.left) d.inv v.inv.left b d.hom v.hom.left a
        (𝟙 D) (𝟙 K.left) (by simp) d.inv_hom_id (congrArg Over.Hom.left v.inv_hom_id) ≪≫
          FramedTorsor.restrictIdIso G D (Over.mk j.left)).symm
    · exact FramedTorsor.restrictCompIso G (A := Over.mk j'.left) (B := Over.mk j.left)
        (C := Over.mk j'.left) d.hom v.hom.left a d.inv v.inv.left b
        (𝟙 D') (𝟙 K'.left) (by simp) d.hom_inv_id (congrArg Over.Hom.left v.hom_inv_id) ≪≫
          FramedTorsor.restrictIdIso G D' (Over.mk j'.left)
  exact F.asEquivalence

/-- Direct restriction of a global point in the new coordinates. -/
def discRestrictionObj (P : FppfTorsor G) (w : K ⟶ P.X) :
    FramedTorsor.Fiber G D (Over.mk j.left) :=
  ⟨P.pullback D.hom, discFramePoint P j w⟩

@[reassoc] private lemma discRestrictionObj_fst (P : FppfTorsor G) (w : K ⟶ P.X) :
    (discRestrictionObj j P w).frame.left ≫ Limits.pullback.fst P.X.hom D.hom = w.left :=
  Limits.pullback.lift_fst _ _ _

/-- The comparison between successive and direct restriction respects the frame. -/
def changeDiscMap (P : FppfTorsor G) (w : K ⟶ P.X) :
    (changeDisc j j' d v h G).functor.obj (discRestrictionObj j P w) ⟶
      discRestrictionObj j' P (v.hom ≫ w) where
  torsorMap := (torsorComparison d.hom P).hom
  comm := by
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext
    · rw [Over.comp_left, Category.assoc, torsorComparison_fst, discRestrictionObj_fst,
        Over.comp_left]
      exact (FramedTorsor.restrictObj_projection_assoc G (A := Over.mk j'.left)
        (B := Over.mk j.left) d.hom v.hom.left (congrArg Over.Hom.left h)
        (discRestrictionObj j P w) (Limits.pullback.fst P.X.hom D.hom)).trans
          (congrArg (v.hom.left ≫ ·) (discRestrictionObj_fst j P w))
    · exact (Over.w _).trans (Over.w _).symm

end Square

section Local
variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {H : GroupScheme (Spec (.of (PowerSeries k)))} [IsAffineHom H.X.hom]
  {u₀ : (discSpec A).left ⟶ S} (e : (baseChange u₀).obj G ≅ discGroup H A)

/-- Classification of the disc fibre with a point on the puncture. -/
def punctureClasses :
    FramedTorsor.Fiber G (Over.mk u₀) (Over.mk (puncture A).left) ≌
      Discrete (Grassmannian H A) := by
  refine discreteClasses (fun P => Quotient.mk _ (framed e P.torsor P.frame)) ?_ ?_ ?_
  · intro y
    induction y using Quotient.inductionOn with | _ q =>
    exact ⟨⟨q.P.changeGroup e.symm, q.frame⟩, framed_cancel e q⟩
  · intro P Q
    rw [framed_eq_iff]
    exact ⟨fun ⟨v, hv⟩ => ⟨⟨v, hv⟩⟩, fun ⟨f⟩ => ⟨f.torsorMap, f.comm⟩⟩
  · exact fun P Q => ⟨fun f g => FramedTorsor.Hom.ext
      (framed_unique e P.frame Q.frame f.torsorMap g.torsorMap f.comm g.comm)⟩

variable (d : Over.mk u₀ ≅ D) (v : Over.mk ((puncture A).left ≫ u₀) ≅ K)
  (h : v.hom ≫ j = DiscLoop.inclusion A u₀ ≫ d.hom)
  [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  {I : Fiber G U} (s : Over.mk i.left ⟶ I.X)

/-- Classify a modification using coordinates on both the disc and puncture. -/
def modificationClasses :
    StructuredArrow ((reindex G i).obj I) (reindex G j) ≌ Discrete (Grassmannian H A) :=
  (transitionEquivalence i j (I := I) s).trans
    ((changeDisc j (DiscLoop.inclusion A u₀) d v h G).trans (punctureClasses e))

variable [Flat ((baseChange U.hom).obj G).X.hom]
  [LocallyOfFinitePresentation ((baseChange U.hom).obj G).X.hom]
  {B : FppfTorsor G} (t : Over.mk (𝟙 U.left) ⟶ (B.pullback U.hom).X)
  (P : FppfTorsor G) (w : U ⟶ P.X)

/-- On the transition of an open section one obtains the class of the
direct pullback, with the section evaluated on the new puncture. -/
theorem modificationClasses_direct :
    ((modificationClasses i j e d v h (I := B.pullback U.hom) (toUnit _ ≫ t)).functor.obj
      (directTorsor i j P (openFrameEquiv (I := B) U t P w))).as =
      Quotient.mk _ (framed e (P.pullback u₀)
        (discFramePoint P (DiscLoop.inclusion A u₀) (v.hom ≫ i ≫ w))) := by
  let R := changeDisc j (DiscLoop.inclusion A u₀) d v h G
  let F := transitionEquivalence i j (I := B.pullback U.hom) (toUnit _ ≫ t)
  let M := directTorsor i j P (openFrameEquiv (I := B) U t P w)
  have eq : F.functor.obj M = discRestrictionObj j P (i ≫ w) :=
    congrArg (FramedTorsor.mk (P.pullback D.hom)) (openFrameEquiv_point t P w i j)
  change ((punctureClasses e).functor.obj (R.functor.obj (F.functor.obj M))).as = _
  rw [eq]
  exact Discrete.eq_of_hom ((punctureClasses e).functor.map
    (changeDiscMap j (DiscLoop.inclusion A u₀) d v h P (i ≫ w)))

end Local
end Langlands.Ngo.Hitchin.DiscProduct
