import Langlands.AlgebraicGeometry.Picard.FieldPicardFunctorRepresentabilityProof
import WeilConjectures.AlgebraicGeometry.Picard.UniversalAdjointSection

/-! # Relative Picard classes of actual line bundles -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AlgebraicGeometry.Picard

namespace LineBundle

/-- The class of an actual line bundle in the Picard group of its scheme. -/
def schemePic {X : Scheme.{u}} (L : LineBundle X) : X.Pic := by
  have : SheafOfModules.IsInvertible L.obj :=
    (isLocallyFreeRankOne_iff_isInvertible _).mp L.property
  have := Scheme.Modules.IsInvertible.of_sheafOfModules L.obj
  exact Scheme.Pic.ofIsInvertible L.obj

/-- The representative chosen for the Picard class recovers the actual bundle. -/
def schemePicIso {X : Scheme.{u}} (L : LineBundle X) :
    (fromSkeleton X.Modules).obj L.schemePic.val ≅ L.obj := by
  have : SheafOfModules.IsInvertible L.obj :=
    (isLocallyFreeRankOne_iff_isInvertible _).mp L.property
  have := Scheme.Modules.IsInvertible.of_sheafOfModules L.obj
  exact Scheme.Pic.ofIsInvertibleIso _

@[simp]
theorem schemePic_pullback {X Y : Scheme.{u}} (g : X ⟶ Y) (L : LineBundle Y) :
    ((LineBundle.pullback g).obj L).schemePic = Scheme.Pic.map g L.schemePic := by
  apply Scheme.Pic.eq_iff_nonempty_iso.mpr
  exact ⟨((LineBundle.pullback g).obj L).schemePicIso ≪≫
    ((Scheme.Modules.pullback g).mapIso L.schemePicIso).symm ≪≫
    (fromSkeletonToSkeletonIso _).symm⟩

end LineBundle

/-- The relative Picard class of an actual bundle on the test family. -/
def picardLineBundleClass {S X : Scheme.{u}} (f : X ⟶ S) (T : Over S)
    (L : LineBundle (pullback f T.hom)) : (picardFunctorGrp f).obj (op T) :=
  toPicardFunctorHom f T L.schemePic

/-- Relative classes of actual bundles are natural in the test scheme. -/
theorem picardLineBundleClass_map {S X : Scheme.{u}} (f : X ⟶ S)
    {T U : Over S} (g : T ⟶ U) (L : LineBundle (pullback f U.hom)) :
    (picardFunctorGrp f).map g.op (picardLineBundleClass f U L) =
      picardLineBundleClass f T ((LineBundle.pullback (baseChangeMap f g)).obj L) := by
  simp only [picardLineBundleClass, LineBundle.schemePic_pullback, toPicardFunctorHom_apply]
  exact ((toPicardFunctor f).naturality_apply g.op L.schemePic).symm

/-- The Picard base-change isomorphism carries the unit to the unit. -/
theorem picardBaseChangeHom_app_one {S S' X X' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {f' : X' ⟶ S'} {q : X' ⟶ X} (h : IsPullback q f' f g) (T : Over S') :
    (picardFunctorIsoOfIsPullback h).hom.app (op T)
      (1 : (picardFunctorGrp f).obj (op ((Over.map g).obj T))) =
        (1 : (picardFunctorGrp f').obj (op T)) := by
  rw [← (toPicardFunctorHom f ((Over.map g).obj T)).map_one, toPicardFunctorHom_apply]
  change (picardFunctorIsoOfIsPullback h).hom.app (op T) ((toPicardFunctor f).app _
    (1 : (pullback f (T.hom ≫ g)).Pic)) = _
  rw [picardFunctorIsoOfIsPullback_hom_app_toPicardFunctor, Scheme.Pic.map_one]
  exact (toPicardFunctorHom f' T).map_one

end Langlands.AlgebraicGeometry.Picard
