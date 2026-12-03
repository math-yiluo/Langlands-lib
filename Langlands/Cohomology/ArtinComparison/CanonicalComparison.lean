import Langlands.Cohomology.ArtinComparison.DirectImage
import Langlands.Cohomology.ArtinComparison.InverseImageExact
import Langlands.Cohomology.DerivedPlusExactSource
import Langlands.Cohomology.ExactBaseChange

/-! # The canonical map from étale to ordinary classical cohomology -/

noncomputable section

universe wE wT wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Cohomology.DerivedPlusExactSource
open Langlands.Geometry.EtaleDerivedSections

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]

set_option hygiene false in
local notation "Γet" => sections X.left R
set_option hygiene false in
local notation "Γcl" => Langlands.Sheaf.CompactSupport.globalSections (X := complexPoints X) (R := R)
set_option hygiene false in
local notation "ClSh" => TopologicalDerivedSections.ModuleSheaf (complexPoints X) R

instance inverseImage_preservesFiniteColimits : PreservesFiniteColimits (inverseImage X R) :=
  inferInstance

instance inverseImage_additive : (inverseImage X R).Additive :=
  Functor.additive_of_preserves_binary_products (inverseImage X R)

/-- The comparison on global sections induced by the unit of classical inverse image. -/
def sectionsComparison : Γet ⟶ inverseImage X R ⋙ Γcl :=
  (Functor.leftUnitor Γet).inv ≫ Functor.whiskerRight (adjunction X R).unit Γet ≫
    (Functor.associator (inverseImage X R) (directImage X R) Γet).hom ≫
    Functor.whiskerLeft (inverseImage X R) (directImageSectionsIso X R).hom

@[simp]
theorem sectionsComparison_app (F : ModuleSheaf X.left R) :
    (sectionsComparison X R).app F =
      (Γet).map ((adjunction X R).unit.app F) ≫ (directImageSectionsIso X R).hom.app
        ((inverseImage X R).obj F) := by
  simp [sectionsComparison]

section BoundedBelow

variable [HasDerivedCategory.{wE} (ModuleSheaf X.left R)] [HasDerivedCategory.{wT} ClSh]
    [HasDerivedCategory.{wR} (ModuleCat.{0} R)]

/-- The canonical derived map from étale to classical sections for bounded-below complexes. -/
def derivedComparison : (Γet).rightDerivedFunctorPlus ⟶
      mapDerivedPlus (inverseImage X R) ⋙ (Γcl).rightDerivedFunctorPlus :=
  rightDerivedComparison (inverseImage X R) Γet Γcl (sectionsComparison X R)

/-- The canonical derived comparison on actual coefficient sheaves. -/
def derivedSectionsComparison : DerivedPlus.derivedComplex Γet ⟶
    inverseImage X R ⋙ DerivedPlus.derivedComplex Γcl :=
  derivedComplexComparison (inverseImage X R) Γet Γcl (sectionsComparison X R)

end BoundedBelow

/-- The natural étale-to-classical map induced on right-derived section functors. -/
def cohomologyComparison (n : ℕ) : cohomology X.left R n ⟶
    inverseImage X R ⋙ TopologicalDerivedSections.ordinaryCohomology (complexPoints X) R n :=
  (Functor.rightUnitor (cohomology X.left R n)).inv ≫
    ExactBaseChange.baseChangeNatTrans ((Functor.rightUnitor Γet).hom ≫ sectionsComparison X R) n

end Langlands.Cohomology.ArtinComparison
