import Langlands.Geometry.EtaleCoefficientUniverseLiftInverseImage
import Langlands.Geometry.EtaleCoefficientUniverseLiftInjective
import Langlands.Cohomology.EtaleSmoothProperInertia.PullbackExt
import Langlands.CategoryTheory.ExtMapTransfer
import WeilConjectures.CategoryTheory.Sites.ModuleCohomologyExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective

/-!
# Inverse image on `Ext` groups and the coefficient universe lift
-/

noncomputable section

universe u w₁ w₂ w₃ w₄

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open scoped AlgebraicGeometry.Etale
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections EtaleCoefficientUniverseLift
open Langlands.CategoryTheory.ExtMapTransfer

set_option autoImplicit false

namespace Langlands.Cohomology.EtaleSmoothProperInertia

variable (R : Type u) [CommRing R]

/-- The lift of `R` is `ULift R` as a module over itself. -/
def coefficientLiftSelfIso :
    (coefficientLift R).obj (ModuleCat.of R R) ≅ ModuleCat.of (LiftRing R) (LiftRing R) :=
  LinearEquiv.toModuleIso
    { toFun := fun x => x
      invFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable (X : Scheme.{u})

/-- The lift of the constant sheaf `R_X` is the constant sheaf `ULift R` of weil-conjectures. -/
def sheafLiftUnitSheafIso :
    (sheafLift R X).obj (unitSheaf X R) ≅
      Sheaf.constantRing X.smallEtaleTopology (LiftRing R) :=
  ((sheafComposeNatIso X.smallEtaleTopology (coefficientLift R)
      (sheafificationAdjunction _ _) (sheafificationAdjunction _ _)).app
        ((Functor.const _).obj (ModuleCat.of R R))).symm ≪≫
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R))).mapIso
      (coefficientLiftSelfIso R)

instance : (sheafLift R X).PreservesInjectiveObjects :=
  ⟨fun {I} _ => injective_sheafLift_obj R X I⟩

section Transfer

variable {X} {Z : Scheme.{u}} (f : Z ⟶ X)
  [HasExt.{w₁} (ModuleSheaf X R)] [HasExt.{w₂} (ModuleSheaf Z R)]
  [HasExt.{w₃} (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R)))]
  [HasExt.{w₄} (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R)))]

/-- **Transfer along the coefficient universe lift.** For `f : Z ⟶ X` and a sheaf `G` of
`R`-modules on `X_ét`, the Library's inverse image along `f` is bijective on `Ext^m(R_X, G)` exactly
when the pullback of weil-conjectures along `f` is bijective on `Ext^m(ULift R_X, G↑)` for the
lifted sheaf `G↑`. -/
theorem bijective_mapExactFunctor_inverseImage_iff_lift (G : ModuleSheaf X R) (m : ℕ) :
    Function.Bijective (fun e : Ext (unitSheaf X R) G m => e.mapExactFunctor (inverseImage f R)) ↔
      Function.Bijective (fun e : Ext (Sheaf.constantRing X.smallEtaleTopology (LiftRing R))
          ((sheafLift R X).obj G) m =>
        e.mapExactFunctor ((f)^*[ModuleCat.{u + 1} (LiftRing R)])) := by
  refine bijective_mapExactFunctor_iff_of_comm (sheafLift R X) (sheafLift R Z) (inverseImage f R)
    ((f)^*[ModuleCat.{u + 1} (LiftRing R)]) (inverseImageLiftUpperStarIso R f).inv
    (sheafLiftUnitSheafIso R X).inv m ?_ ?_
  · exact (bijective_mk₀_comp _ _ m).comp
      ((sheafLift R X).mapExt_bijective_of_preservesInjectiveObjects (unitSheaf X R) G m)
  · exact (bijective_mk₀_comp _ _ m).comp
      ((sheafLift R Z).mapExt_bijective_of_preservesInjectiveObjects _ _ m)

end Transfer

end Langlands.Cohomology.EtaleSmoothProperInertia
