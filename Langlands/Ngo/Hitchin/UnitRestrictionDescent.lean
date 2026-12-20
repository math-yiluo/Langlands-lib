import Langlands.Ngo.Hitchin.UnitRestriction
import Langlands.AlgebraicGeometry.AlgebraicSpace.LocalRepresentationProperties

/-! # Gluing the unit group of a finite locally free cover -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.UnitRestriction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {X Y X' Y' : Scheme.{u}} (p : X ⟶ Y)

/-- The full sheaf of maps from a pulled back test to the multiplicative group. -/
abbrev restrictionSheaf : FppfSheaf Y :=
  (weilRestriction p).obj ((schemeSheaf X).obj (Gm X).X)

/-- Restricting this sheaf to `Y'` gives the same construction for the new cover. -/
def restrictionSheafIso {q : X' ⟶ X} {p' : X' ⟶ Y'} {b : Y' ⟶ Y}
    (h : IsPullback q p' p b) :
    (Over.map b).op ⋙ (restrictionSheaf p).obj ≅ (restrictionSheaf p').obj :=
  weilRestrictionBaseChangePresheafIso h ((schemeYoneda X).obj (Gm X).X) ≪≫
    Functor.isoWhiskerLeft (Over.pullback p').op
      ((schemeYonedaBaseChangeIso q (Gm X).X).symm ≪≫
        (schemeYoneda X').mapIso ((Grp.forget _).mapIso (Gm.baseChangeIso q)))

/-- The representing scheme inherits a group law from global units. -/
private theorem groupOfModel (N : Over Y) (ha : IsAffineHom N.hom) (hs : Smooth N.hom)
    (r : (restrictionSheaf p).obj.RepresentableBy N) :
    ∃ J : CommGroupScheme Y, IsAffineHom J.X.hom ∧ Smooth J.X.hom ∧ Nonempty (UnitRestriction p J) := by
  let F := (Over.pullback p).op ⋙ Gm.unitsFunctor X
  let s : (F ⋙ forget _).RepresentableBy N := {
    homEquiv := r.homEquiv.trans (Equiv.ulift.trans (Gm.homEquiv _))
    homEquiv_comp := by
      intro T U a x
      rw [Equiv.trans_apply, r.homEquiv_comp]
      exact Gm.homEquiv_comp ((Over.pullback p).map a) (r.homEquiv x).down }
  let _ := CommGrpObj.ofRepresentableBy N F s
  let J : CommGroupScheme Y := { X := N }
  let e := yonedaGrpObjIsoOfRepresentableBy N (F ⋙ forget₂ CommGrpCat GrpCat) s
  refine ⟨J, ha, hs, ⟨⟨fun T => (e.app (op T)).groupIsoToMulEquiv, ?_⟩⟩⟩
  intro T T' a x
  exact s.homEquiv_comp a x

/-- The affine-base case of representability suffices on all schemes. The affine
comparison need only be a natural equivalence of sets. -/
theorem of_affine
    (localModel : ∀ {A B : Scheme.{u}} (f : A ⟶ B) [IsFinite f] [Flat f]
      [LocallyOfFinitePresentation f] [IsAffine B],
      ∃ H : Over B, IsAffineHom H.hom ∧ Smooth H.hom ∧
        ∃ e : ∀ T : Over B, (T ⟶ H) ≃ ((Over.pullback f).obj T ⟶ (Gm A).X),
          ∀ {T T' : Over B} (a : T' ⟶ T) (x : T ⟶ H),
            e T' (a ≫ x) = (Over.pullback f).map a ≫ e T x) :
    UnitRestrictionStatement.{u} := by
  intro X Y p _ _ _
  have localRep {B : Scheme.{u}} [IsAffine B] (b : B ⟶ Y) :
      ∃ H : Over B, IsAffineHom H.hom ∧ Smooth H.hom ∧
        Nonempty ((schemeYoneda B).obj H ≅ (Over.map b).op ⋙ (restrictionSheaf p).obj) := by
    let f := pullback.snd p b
    obtain ⟨H, ha, hs, e, he⟩ := localModel f
    let r : (restrictionSheaf f).obj.RepresentableBy H := {
      homEquiv {T} := (e T).trans Equiv.ulift.symm
      homEquiv_comp := by
        intro T U a x
        exact congrArg ULift.up (he a x) }
    exact ⟨H, ha, hs, ⟨(Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _) r ≪≫
      (restrictionSheafIso p (IsPullback.of_hasPullback p b)).symm⟩⟩
  let C := Y.affineCover
  choose H ha hs e using fun i => localRep (C.f i)
  obtain ⟨N, ⟨d⟩⟩ := LocalRepresentation.exists_representation (restrictionSheaf p).property C H
    (fun i => (e i).some)
  exact groupOfModel p N
    (LocalRepresentation.property_of_local_representations (@IsAffineHom) N d C H
      (fun i => (e i).some) ha)
    (LocalRepresentation.property_of_local_representations (@Smooth) N d C H
      (fun i => (e i).some) hs)
    ((Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _).symm d)

#print axioms of_affine

end Langlands.Ngo.Hitchin.UnitRestriction
