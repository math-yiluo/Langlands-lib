import Langlands.Geometry.Building.PrasadUnramifiedTransporterStatement
import Langlands.GroupScheme.UnramifiedSubgroupCosetStatement

/-! # Descent modulo the zero fixer of an apartment -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open private extendedAffineHom from Langlands.Geometry.Building.PrasadUnramifiedTransporterStatement
attribute [local instance] extendedAffineHom

/-- A stable coset of the whole-apartment zero fixer contains a rational point
when the apartment centralizer is the base change of a centralizer over `F`. -/
def PrasadApartmentCosetStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (iT : T.toGrp ⟶ G),
    IsClosedSubgroup iT →
    ∀ (B : MaximalUnramified.BuildingData F (baseChanged F (inertiaFixedField F) G)),
      MaximalUnramified.SemilinearApartmentData B →
      torusCentralizer B.i = torusCentralizer
        (T := (CommGroupScheme.baseChange (baseMap F (inertiaFixedField F))).obj T)
        ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map iT) →
      ∀ E : UnramifiedZeroDatum F (baseChanged F (inertiaFixedField F) G),
        HasRationalCosetRepresentatives F (inertiaFixedField F) G
          (E.zeroPoints ⊓ B.pointwiseFixer (B.apartmentMap '' Set.univ))

end Langlands.Geometry.Building
