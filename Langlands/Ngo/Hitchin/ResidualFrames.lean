import Langlands.Ngo.Hitchin.ResidualLattice
import Langlands.Ngo.Hitchin.TorsorTranslation

/-! # Comparing the global Picard factor with residual frame equations -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Stacks.PointGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

variable {C : Scheme.{u}} {H : GroupScheme C} [IsCommMonObj H.X] [IsAffineHom H.X.hom]
  [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]

/-- Move the inverse factor back to the other side of a comparison, keeping
all arrows and orienting them from the source global torsor. -/
def differenceArrows (B B' L : FppfTorsor H) :
    (L ≅ (tensorTorsors B'.inverse B).Q) ≃ (B ⟶ (tensorTorsors B' L).Q) := by
  let e := tensorEquivalence B'
  let flip : (L ≅ e.inverse.obj B) ≃ (e.inverse.obj B ≅ L) :=
    ⟨Iso.symm, Iso.symm, fun _ => rfl, fun _ => rfl⟩
  exact flip.trans <| (Groupoid.isoEquivHom _ _).trans <|
    e.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr (e.counitIso.app B) (Iso.refl _))

namespace ResidualProduct

variable {S : Scheme.{u}} (R : ResidualProduct S) (T : Over S)

/-- Realization of framed points as unframed torsors on a curve. The arrows
remember changes of frame and the group law realizes contracted products. -/
structure FrameModel (H : GroupScheme C) [IsCommMonObj H.X] where
  obj : (T ⟶ R.framed.X) → FppfTorsor H
  cover (B : FppfTorsor H) : ∃ z, Nonempty (obj z ≅ B)
  arrows (z z' : T ⟶ R.framed.X) : (obj z ⟶ obj z') ≃
    {m : T ⟶ R.frames.X // (m ≫ R.marking) * z = z'}
  product (z z' : T ⟶ R.framed.X) (D : ContractedProduct (obj z) (obj z')) :
    Nonempty (D.Q ≅ obj (z * z'))

namespace FrameModel

variable {R T} (F : R.FrameModel T H)

/-- Choose a lift of an unframed object to the framed group. -/
def lift (B : FppfTorsor H) : T ⟶ R.framed.X := (F.cover B).choose

def liftIso (B : FppfTorsor H) : F.obj (F.lift B) ≅ B := (F.cover B).choose_spec.some

/-- Compute the second equation for a transporter whose residual gluing
represents the original glued torsor. -/
def comparison (B B' L : FppfTorsor H) (d : T ⟶ R.localGroup.X)
    (e : F.obj (d ≫ R.glue) ≅ L) :
    (L ≅ (tensorTorsors B'.inverse B).Q) ≃
      LocalQuotient.FrameEquation R (F.lift B) (F.lift B') d := by
  let P := tensorTorsors (F.obj (F.lift B')) (F.obj (d ≫ R.glue))
  let i := asIso (P.map (tensorTorsors B' L) (F.liftIso B').hom e.hom)
  let j := i.symm ≪≫ (F.product (F.lift B') (d ≫ R.glue) P).some
  exact (differenceArrows B B' L).trans <|
    (Iso.homCongr (F.liftIso B).symm j).trans (F.arrows _ _)

section
variable [Flat R.group.X.hom] [LocallyOfFinitePresentation R.group.X.hom]

/-- Moving only the frame gives an arrow in the residual quotient. -/
def changeFrame (y : T ⟶ R.localSpace) (z z' : T ⟶ R.framed.X) (i : F.obj z ⟶ F.obj z') :
    R.point y z ⟶ R.point y z' := by
  let m := F.arrows z z' i
  refine R.pointArrows y y z z' ⟨(1, m.val), R.localAction.act_one y, ?_⟩
  have := R.glue_mul
  change (m.val ≫ R.marking) * z = z' * ((1 : T ⟶ R.localGroup.X) ≫ R.glue)
  rw [MonObj.one_comp, mul_one]
  exact m.property

private def ofGroupoid {A : Type*} [Category* A] [IsGroupoid A] {X Y : A} (f : X ⟶ Y) :
    X ≅ Y := asIso f

/-- A chosen lift of the underlying torsor suffices in place of any given frame. -/
def liftPointIso (y : T ⟶ R.localSpace) (z : T ⟶ R.framed.X) :
    R.point y (F.lift (F.obj z)) ≅ R.point y z := by
  let := R.action
  have : IsGroupoid (Obj R.quotient T) := QuotientObject.quotient_isGroupoid R.group R.space _
  exact ofGroupoid (A := Obj R.quotient T) (F.changeFrame y _ z (F.liftIso (F.obj z)).hom)

end
end FrameModel
end ResidualProduct
end Langlands.Ngo.Hitchin.DiscProduct
