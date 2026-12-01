import Langlands.Geometry.Analytic.FixedFieldHausdorffTopology
import Mathlib.CategoryTheory.Sites.Pullback

/-! # Comparison of the ordinary and completed Galois topoi -/

noncomputable section

open CategoryTheory
open Langlands.Analytic.SaturatedAtlasPresentation (GroundFieldExtensionEtaleStatement)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField

variable (p : ℕ) [Fact p.Prime] (F : Type u)
  [NormedField F] [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
  [IsUltrametricDist F] [CompleteSpace F]

variable (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
  (X : (fixedFieldHausdorffProperty.{u, v} (of F)).FullSubcategory)

/-- The ordinary-to-equivariant inverse-image construction for étale sheaves.
It sheafifies the left Kan extension along completed scalar extension. -/
def completedGaloisEtaleSetInverseImage :
    Sheaf (fixedFieldHausdorffEtaleTopology X) (Type (max (u + 1) (v + 1))) ⥤
      Sheaf (semilinearEquivariantEtaleTopology ((completedGaloisSemilinearExtension p F).obj X))
        (Type (max (u + 1) (v + 1))) :=
  sheafToPresheaf _ _ ⋙ (completedGaloisEtaleExtension p F hE X).op.lan ⋙ presheafToSheaf _ _

/-- The ordinary-to-equivariant inverse-image construction for quasi-étale
sheaves, using the compact-probe topologies. -/
def completedGaloisQuasiEtaleInverseImage :
    Sheaf (fixedFieldHausdorffQuasiEtaleTopology X) (Type (max (u + 1) (v + 1))) ⥤
      Sheaf (semilinearEquivariantQuasiEtaleTopology
        ((completedGaloisSemilinearExtension p F).obj X)) (Type (max (u + 1) (v + 1))) :=
  sheafToPresheaf _ _ ⋙ (completedGaloisQuasiEtaleExtension p F hE X).op.lan ⋙ presheafToSheaf _ _

/-- The site functors of completed scalar extension are continuous and their
inverse images are equivalences on étale and quasi-étale sheaves of sets. -/
def CompletedGaloisToposComparisonStatement : Prop :=
  ∀ (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
    (X : (fixedFieldHausdorffProperty.{u, v} (of F)).FullSubcategory),
    let Y := (completedGaloisSemilinearExtension p F).obj X
    (completedGaloisEtaleExtension p F hE X).IsContinuous
      (fixedFieldHausdorffEtaleTopology X) (semilinearEquivariantEtaleTopology Y) ∧
    (completedGaloisQuasiEtaleExtension p F hE X).IsContinuous
      (fixedFieldHausdorffQuasiEtaleTopology X) (semilinearEquivariantQuasiEtaleTopology Y) ∧
    (completedGaloisEtaleSetInverseImage p F hE X).IsEquivalence ∧
    (completedGaloisQuasiEtaleInverseImage p F hE X).IsEquivalence

end Langlands.Analytic.SpaceOverField
