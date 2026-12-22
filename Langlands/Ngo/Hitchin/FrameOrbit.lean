import Langlands.Ngo.Hitchin.FrameTranslation
import Langlands.Ngo.Hitchin.DiscOrbit

/-! # The open orbit from relative frames -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {S : Scheme.{u}} {G H : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  [IsCommMonObj H.X] [IsAffineHom H.X.hom]

/-- Remove a pointed torsor from the right of the tensor product. -/
def tensorRightUnit (R : FppfTorsor H) {L : FppfTorsor H} (s : 𝟙_ (Over S) ⟶ L.X) :
    (tensorBy R).obj L ≅ R :=
  asIso ((tensorTorsors R L).braiding (tensorTorsors L R)) ≪≫
    (asIso ((tensorTorsors L R).unitHom s)).symm

namespace RegularAction

variable [IsAffineHom G.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
  {T Y : Type (u+1)} [Category.{u} T] [Category.{u} Y]
  {r : T ⥤ QuotientObject G Z} {P : T} {j : Y ⥤ FppfTorsor H} {I : Y} {F : Y → (T ≌ T)}

/-- Transport translations back along the classification by frame torsors.
The identity frame gives the base point with no trivialization of the reference bundle. -/
def frameOrbit
    (A : RegularAction (r.obj P) H) (e : ∀ Q, LocallyRelated (r.obj P) Q)
    (s : 𝟙_ (Over S) ⟶ (j.obj I).X)
    (B : ∀ R, NaturalTranslation A (j.obj R) r ((F R).functor ⋙ r)) : OpenOrbit r P j I F := by
  let d := A.frameEquivalence e
  let t : 𝟙_ (Over S) ⟶ (d.functor.obj (r.obj P)).X := (A.models e (r.obj P)).identityFrame
  refine {
    translate := fun R => d.trans ((tensorEquivalence (j.obj R)).trans d.symm)
    restrictIso := fun R => ?_
    orbit := d.inverse
    fullyFaithful := d.fullyFaithfulInverse
    orbitIso := fun R => d.inverse.mapIso (tensorRightUnit (j.obj R) t)
    unitIso := d.inverse.mapIso ((tensorRightUnit (j.obj I) t).symm ≪≫
      ((tensorUnit s).app (d.functor.obj (r.obj P))).symm) ≪≫ (d.unitIso.app (r.obj P)).symm }
  exact Functor.isoWhiskerLeft ((F R).functor ⋙ r) d.unitIso ≪≫
    Functor.isoWhiskerRight ((B R).comparison (A.models e)).symm d.inverse

/-- Every pair on the open belongs to the orbit. -/
theorem frameOrbit_essSurj
    (A : RegularAction (r.obj P) H) (e : ∀ Q, LocallyRelated (r.obj P) Q)
    (s : 𝟙_ (Over S) ⟶ (j.obj I).X)
    (B : ∀ R, NaturalTranslation A (j.obj R) r ((F R).functor ⋙ r)) :
    (A.frameOrbit e s B).orbit.EssSurj :=
  inferInstanceAs (A.frameEquivalence e).inverse.EssSurj

end RegularAction
end Langlands.Ngo.Hitchin.DiscProduct
