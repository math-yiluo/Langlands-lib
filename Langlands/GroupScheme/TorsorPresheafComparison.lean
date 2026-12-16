import Langlands.GroupScheme.TorsorTwistDescent
import Langlands.GroupScheme.RepresentedPresheafTorsor
import Langlands.AlgebraicGeometry.AlgebraicSpace.Basic

/-! # From scheme torsors to presheaf actions and back -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.GroupScheme

variable {S : Scheme.{u}} {G : GroupScheme S}

namespace PresheafTorsor

variable {F F' : (Over S)ᵒᵖ ⥤ Type (u + 1)}

/-- An equivariant natural transformation of presheaves with simply transitive actions. -/
@[ext] structure ActionMap (A : Action G F) (B : Action G F') where
  hom : F ⟶ F'
  equivariant : ∀ {Z : Over S} (g : Z ⟶ G.X) (x : F.obj (op Z)),
    hom.app (op Z) (A.act g x) = B.act g (hom.app (op Z) x)

/-- A representing scheme with fppf structure map realizes a presheaf action as a torsor. -/
def Action.realize (A : Action G F) {X : Over S} (E : F.RepresentableBy X)
    [Flat X.hom] [LocallyOfFinitePresentation X.hom] [Surjective X.hom] : FppfTorsor G where
  X := X
  action := A.representedAction E
  flat := inferInstance
  lfp := inferInstance
  surjective := inferInstance
  isIso_leftSMul := A.representedAction_leftSMul_isIso E

lemma Action.realize_smul (A : Action G F) {X : Over S} (E : F.RepresentableBy X)
    [Flat X.hom] [LocallyOfFinitePresentation X.hom] [Surjective X.hom]
    {Z : Over S} (g : Z ⟶ G.X) (x : Z ⟶ (A.realize E).X) :
    E.homEquiv (g • x) = A.act g (E.homEquiv x) :=
  A.representedAction_equivariant E g x

/-- In particular this applies to the smooth affine models of presheaf torsors. -/
def SmoothAffineModel.torsor (M : SmoothAffineModel F) (A : Action G F) : FppfTorsor G := by
  have := M.smooth
  have := M.surjective
  exact A.realize M.represents

end PresheafTorsor

namespace FppfTorsor

variable (P Q : FppfTorsor G)

/-- The lifted functor of points, in the universe of `PresheafTorsor.Action`. -/
abbrev points := (schemeYoneda S).obj P.X

theorem isSheaf_points : CategoryTheory.Presheaf.IsSheaf (Scheme.fppfTopology.over S) P.points :=
  ((schemeSheaf S).obj P.X).property

def representsPoints : P.points.RepresentableBy P.X where
  homEquiv := Equiv.ulift.symm
  homEquiv_comp _ _ := rfl

private abbrev pointDown {Z : Over S} (x : P.points.obj (op Z)) : Z ⟶ P.X := x.down

/-- On all tests use the action of the original scheme torsor. -/
def pointsAction : PresheafTorsor.Action G P.points where
  act g x := ⟨g • P.pointDown x⟩
  one_act x := congrArg ULift.up (one_smul (_ ⟶ G.X) (P.pointDown x))
  mul_act g h x := congrArg ULift.up (mul_smul g h (P.pointDown x))
  naturality t g x := congrArg ULift.up (ModObj.comp_smul t g (P.pointDown x))
  simplyTransitive x y := by
    obtain ⟨g, hg, hu⟩ := P.simplyTransitive x.down y.down
    exact ⟨g, congrArg ULift.up hg, fun k hk => hu k (congrArg ULift.down hk)⟩

lemma pointsAction_diff {Z : Over S} (p p' : Z ⟶ P.X) :
    P.pointsAction.diff (Z := Z) ⟨p⟩ ⟨p'⟩ = torsorDiff P.isIso_leftSMul p p' :=
  eq_torsorDiff P.isIso_leftSMul
    (congrArg ULift.down (P.pointsAction.diff_act (Z := Z) ⟨p⟩ ⟨p'⟩))

/-- Reconstructing the action on the representing scheme recovers the torsor. -/
def realizePoints : P.pointsAction.realize P.representsPoints ⟶ P where
  iso := Iso.refl P.X
  equivariant g p := by
    have he := P.pointsAction.realize_smul P.representsPoints g p
    change (g • p) ≫ 𝟙 P.X = g • (p ≫ 𝟙 P.X)
    erw [Category.comp_id, Category.comp_id]
    exact congrArg ULift.down he

variable {P Q}

def Hom.pointsMap (a : P ⟶ Q) : PresheafTorsor.ActionMap P.pointsAction Q.pointsAction where
  hom := (schemeYoneda S).map a.iso.hom
  equivariant g x := congrArg ULift.up (a.equivariant g x.down)

variable (P Q)

/-- Equivariant natural transformations of the point actions are precisely the
arrows of the torsor groupoid. -/
def pointsMapEquiv : (P ⟶ Q) ≃ PresheafTorsor.ActionMap P.pointsAction Q.pointsAction :=
  Equiv.ofBijective Hom.pointsMap (by
    constructor
    · intro a b he
      apply Hom.ext
      apply Iso.ext
      apply (schemeYoneda S).map_injective
      exact congrArg PresheafTorsor.ActionMap.hom he
    · intro a
      obtain ⟨f, hf⟩ := (schemeYoneda S).map_surjective a.hom
      have he {Z : Over S} (g : Z ⟶ G.X) (x : Z ⟶ P.X) :
          (g • x) ≫ f = g • (x ≫ f) := by
        have h := a.equivariant g ⟨x⟩
        rw [← hf] at h
        exact congrArg ULift.down h
      let b : P.EquivariantMap Q.X := ⟨f, he⟩
      exact ⟨b.toHom, PresheafTorsor.ActionMap.ext hf⟩)

end FppfTorsor
end Langlands.GroupScheme
