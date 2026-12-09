import Langlands.Geometry.Building.UnramifiedDepth.Finite.UpperLie
import Langlands.Geometry.Building.UnramifiedDepth.Finite.LieCoefficientIso
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Point and Lie maps induced by an isomorphism after scalar extension -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

section ScalarExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} {H : GroupScheme (Spec (CommRingCat.of K))}
  (g : baseChanged k K G ≅ H)

/-- Extend a rational point and apply the specified isomorphism. -/
def scalarExtensionPointMap : rationalPoints G →* rationalPoints H :=
  (rationalPoints.map g.hom).comp (rationalExtend k K G)

theorem scalarExtensionPointMap_bijective (h : Function.Bijective (algebraMap k K)) :
    Function.Bijective (scalarExtensionPointMap g) := by
  let e := isoPointsEquiv g (Over.mk (𝟙 (Spec (CommRingCat.of K))))
  exact e.bijective.comp (rationalExtend_bijective_of_bijective k K G h)

theorem scalarExtensionPointMap_innerIso (p : rationalPoints H) :
    scalarExtensionPointMap (g ≪≫ H.innerIso p) =
      (MulAut.conj p).toMonoidHom.comp (scalarExtensionPointMap g) := by
  refine MonoidHom.ext fun x => ?_
  change rationalPoints.map (g.hom ≫ (H.innerIso p).hom) (rationalExtend k K G x) =
    (MulAut.conj p) (rationalPoints.map g.hom (rationalExtend k K G x))
  rw [rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
  rfl

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (R A : Type u) [CommRing A] [Algebra A K]

/-- Extend a generic Lie vector and apply the differential of the specified isomorphism. -/
def scalarExtensionLieMap : GenericLie R G →+ GenericLie A H :=
  (GenericLie.map A g.hom).toAddMonoidHom.comp (GenericLie.baseChangeMap R A K G)

theorem scalarExtensionLieMap_bijective (h : Function.Bijective (algebraMap k K)) :
    Function.Bijective (scalarExtensionLieMap g R A) :=
  GenericLie.map_comp_baseChangeMap_bijective_of_bijective g h

theorem scalarExtensionLieMap_apply (X : GenericLie R G) :
    scalarExtensionLieMap g R A X =
      GenericLie.map A g.hom (GenericLie.baseChangeMap R A K G X) := rfl

end ScalarExtension

section Tower

variable {l L K : Type u} [Field l] [Field L] [Field K] [Algebra l L] [Algebra l K]
  [Algebra L K] [IsScalarTower l L K]
  {G : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
  (g : baseChanged L K (baseChanged l L G) ⟶ H) (f : baseChanged l K G ⟶ H)
  (R A : Type u) [CommRing A] [Algebra A K]

set_option maxHeartbeats 1300000 in
/-- When the specified isomorphism factors through the tower comparison,
the scalar extension map factors through relative extension on Lie vectors. -/
theorem map_comp_baseChangeMap_eq_upperLieMap (hg : g = (towerBaseChangeIso l L K G).hom ≫ f)
    (X : GenericLie R (baseChanged l L G)) :
    GenericLie.map A g (GenericLie.baseChangeMap R A K (baseChanged l L G) X) =
      upperLieMap l L K f R A X := by
  subst g
  have he := @upperLieMap_apply_composite l L K _ _ _ _ _ _ _
    G _ H _ f R A _ _ X
  exact he.symm

set_option maxHeartbeats 1300000 in
/-- Evaluation of the scalar extension differential through its tower factorization. -/
theorem scalarExtensionLieMap_upper_apply
    (i : baseChanged L K (baseChanged l L G) ≅ H)
    (hi : i.hom = (towerBaseChangeIso l L K G).hom ≫ f)
    (X : GenericLie R (baseChanged l L G)) :
    scalarExtensionLieMap i R A X = upperLieMap l L K f R A X :=
  (scalarExtensionLieMap_apply i R A X).trans
    (@map_comp_baseChangeMap_eq_upperLieMap l L K _ _ _ _ _ _ _
      G _ H _ i.hom f R A _ _ hi X)

end Tower

end Langlands.Geometry.Building
