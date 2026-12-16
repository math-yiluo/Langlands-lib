import Langlands.GroupScheme.Loop.FrameBaseChange
import Langlands.GroupScheme.Loop.Picard
import Langlands.GroupScheme.TorsorProductPullback

/-! # Functoriality of the local Picard group -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor FppfTorsor.TwistBaseChange

variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k}
    {J : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}

namespace Framed

def mapProduct (f : A ⟶ B) (x y : Framed J A) (D : ContractedProduct x.P y.P) :
    ContractedProduct (x.map f).P (y.map f).P :=
  (D.pullback (discSpecMap f).left).changeGroup
    (Descent.pullbackComparison (discSpec A).hom (discSpecMap f).left (discSpec B).hom
      (Over.w (discSpecMap f)) J)

theorem map_product (f : A ⟶ B) (x y : Framed J A) (D : ContractedProduct x.P y.P) :
    (x.product y D).map f = (x.map f).product (y.map f) (mapProduct f x y D) := by
  have h : ((x.product y D).map f).frame =
      lift (x.map f).frame (y.map f).frame ≫ binary (discSpecMap f).left D.q := by
    apply (point (discSpecMap f).left D.Q.X (Over.mk (puncture B).left)).injective
    refine (point_frame f (x.product y D)).trans ?_
    refine Eq.trans ?_ (point_binary _ D.q (x.map f).frame (y.map f).frame).symm
    rw [point_frame f x, point_frame f y]
    exact comp_lift_assoc _ _ _ _
  exact congrArg (fun a : _ ⟶ ((x.product y D).map f).P.X =>
    (⟨((x.product y D).map f).P, a⟩ : Framed J B)) h

end Framed

namespace Picard

variable [IsCommMonObj J.X] (ht : TwistedTorsorStatement.{u}) [IsAffineHom J.X.hom]

theorem map_mul (f : A ⟶ B) (x y : Grassmannian J A) :
    mapGrassmannian J f (mul ht x y) =
      mul ht (mapGrassmannian J f x) (mapGrassmannian J f y) := by
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  have : IsAffineHom (discGroup J A).X.hom := by
    change IsAffineHom (pullback.snd J.X.hom (discSpec A).hom)
    set_option backward.isDefEq.respectTransparency false in
      exact MorphismProperty.pullback_snd _ _ (inferInstance : IsAffineHom J.X.hom)
  let D := (ContractedProduct.nonempty ht x.P y.P).some
  rw [mul_mk ht x y D]
  change Quotient.mk _ ((x.product y D).map f) =
    mul ht (Quotient.mk _ (x.map f)) (Quotient.mk _ (y.map f))
  rw [Framed.map_product, mul_mk ht _ _ (Framed.mapProduct f x y D)]

variable [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

omit [IsCommMonObj J.X] [IsAffineHom J.X.hom] in
theorem map_unit (f : A ⟶ B) : mapGrassmannian J f (unit J A) = unit J B := by
  have h := ofLoop_map_rel J f (1 : (loop J).obj A)
  rw [_root_.map_one] at h
  exact Quotient.sound h

/-- The local Picard functor over the residue ring, assuming existence of twists. -/
def functorOfTwists (ht : TwistedTorsorStatement.{u})
    (J : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))) [IsCommMonObj J.X]
    [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom] :
    CommAlgCat.{u} k ⥤ CommGrpCat.{u+1} := by
  letI (R : CommAlgCat.{u} k) := commGroup ht J R
  exact {
    obj := fun R => CommGrpCat.of (Grassmannian J R)
    map := fun f => CommGrpCat.ofHom {
      toFun := mapGrassmannian J f
      map_one' := map_unit f
      map_mul' := map_mul ht f }
    map_id := fun R => by
      ext x
      exact ConcreteCategory.congr_hom ((grassmannian J).map_id R) x
    map_comp := fun f g => by
      ext x
      exact ConcreteCategory.congr_hom ((grassmannian J).map_comp f g) x }

variable (J)
theorem forget_functorOfTwists :
    functorOfTwists ht J ⋙ forget CommGrpCat = grassmannian J := rfl

end Picard

end Langlands.GroupScheme.Loop
