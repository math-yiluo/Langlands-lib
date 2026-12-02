import Langlands.Geometry.EtaleGeometricCoefficientPullback
import Langlands.CategoryTheory.DerivedPlusGeneratorDetection

/-!
# Bijectivity of étale cohomology pullback from bijectivity on `Ext` groups
-/

noncomputable section

universe u wX wZ wR w₁ w₂

open CategoryTheory Limits AlgebraicGeometry
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
open Langlands.CategoryTheory.DerivedPlusGeneratorDetection

set_option autoImplicit false

namespace Langlands.Cohomology.EtaleSmoothProperInertia

set_option backward.isDefEq.respectTransparency false

/-- The constant sheaf `R_X` on the small étale site of `X`. -/
abbrev unitSheaf (X : Scheme.{u}) (R : Type u) [CommRing R] : ModuleSheaf X R :=
  (constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R)

variable {X Z : Scheme.{u}} (f : Z ⟶ X) (R : Type u) [CommRing R]
  [HasDerivedCategory.{wX} (ModuleSheaf X R)] [HasDerivedCategory.{wZ} (ModuleSheaf Z R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- If the right derived global sections of the unit of the derived inverse-image adjunction is
invertible at `G[0]`, the étale cohomology pullback is bijective at `G` in every degree. -/
theorem bijective_cohomologyPullback_app_of_isIso (G : ModuleSheaf X R)
    (hG : IsIso ((EtaleDerivedSectionsPlus.rightDerivedFunctor X R).map
      ((EtaleDerivedAdjunction.adjunction f R).unit.app
        ((DerivedCategory.Plus.singleFunctor _ 0).obj G)))) (q : ℕ) :
    Function.Bijective ((cohomologyPullback f R q).app G) := by
  have h₁ : IsIso ((sheafDerivedPullback f R).app G) := by
    simp only [sheafDerivedPullback, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id, derivedPullback_app]
    infer_instance
  have h₂ : IsIso ((cohomologyPullback f R q).app G) := by
    simp only [cohomologyPullback, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Category.id_comp]
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).1 h₂

/-- **Pullback in étale cohomology from `Ext`.** Let `f : Z ⟶ X` be a morphism of schemes and `G` a
sheaf of `R`-modules on `X_ét`. If for every `m` the inverse image along `f` induces a bijection
`Ext^m(R_X, G) ⟶ Ext^m(f^* R_X, f^* G)`, then the pullback
`H^q(X_ét, G) ⟶ H^q(Z_ét, f^* G)` is bijective in every degree `q`. -/
theorem bijective_cohomologyPullback_app_of_bijective_mapExactFunctor
    [HasExt.{w₁} (ModuleSheaf X R)] [HasExt.{w₂} (ModuleSheaf Z R)] (G : ModuleSheaf X R)
    (h : ∀ m : ℕ, Function.Bijective
      (fun e : Abelian.Ext (unitSheaf X R) G m => e.mapExactFunctor (inverseImage f R)))
    (q : ℕ) :
    Function.Bijective ((cohomologyPullback f R q).app G) := by
  refine bijective_cohomologyPullback_app_of_isIso f R G ?_ q
  have : (Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u} R)).Additive :=
    inferInstanceAs (sections X R).Additive
  have : PreservesFiniteLimits (constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)) := by
    unfold constantSheaf
    infer_instance
  change IsIso ((Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u} R)).rightDerivedFunctorPlus.map _)
  refine isIso_rightDerivedFunctorPlus_map_of_bijective
    (constantSheafΓAdj X.smallEtaleTopology (ModuleCat.{u} R)) _ (fun n => ?_)
  refine (bijective_comp_unit_iff (EtaleDerivedAdjunction.adjunction f R) _ _).2 ?_
  exact bijective_mapDerivedCategoryPlus_map_of_bijective_mapExactFunctor
    (inverseImage f R) (unitSheaf X R) G h n

end Langlands.Cohomology.EtaleSmoothProperInertia
