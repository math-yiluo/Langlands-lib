import Langlands.Geometry.Analytic.CompletedGaloisToposComparison
import Langlands.Sheaf.Equivariant.CompletedGaloisInverseImage

/-! # Module sheaves and completed Galois descent -/

noncomputable section

open CategoryTheory
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor)
open Langlands.Analytic.SaturatedAtlasPresentation (GroundFieldExtensionEtaleStatement etale)

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField

section FixedField

variable {K : CompleteUltrametricField.{u}}
  (X : (fixedFieldHausdorffProperty.{u, v} K).FullSubcategory)

/-- The topology of saturated étale coverings and the topology of jointly
surjective families agree on Hausdorff étale test objects: saturation keeps
the underlying space. -/
theorem fixedFieldHausdorffEtaleTopology_eq :
    fixedFieldHausdorffEtaleTopology X = fixedFieldHausdorffTopology etale X := by
  rw [fixedFieldHausdorffEtaleTopology, fixedFieldHausdorffTopology,
    fixedFieldHausdorffPrecoverage, SaturatedAtlasPresentation.etalePrecoverage,
    ← Precoverage.comap_comp]
  congr 2
  change (MorphismProperty.Over.forget _ ⊤ X ⋙ Over.forget X ⋙
      (fixedFieldHausdorffProperty K).ι) ⋙
      ((localizedSaturationFunctor (K := K.carrier) ⋙
        SaturatedAtlasPresentation.localizedSpaceFunctor) ⋙ forget TopCat) = _
  rw [CompatibleAtlasPresentation.localizedSaturationFunctor_spaceFunctor]
  rfl

end FixedField

variable (p : ℕ) [Fact p.Prime] (F : Type u)
  [NormedField F] [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
  [IsUltrametricDist F] [CompleteSpace F]
  (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
  (X : (fixedFieldHausdorffProperty.{u, v} (of F)).FullSubcategory)
  (R : Type (max (u + 1) (v + 1) w)) [CommRing R]

local notation "Y" => (completedGaloisSemilinearExtension p F).obj X
set_option hygiene false in
local notation "Coefficients" => ModuleCat.{max (u + 1) (v + 1) w} R

/-- Completed scalar extension is continuous for the saturated étale
coverings of the original field. -/
theorem completedGaloisEtaleExtension_isContinuous_fixedFieldHausdorffEtaleTopology :
    (completedGaloisEtaleExtension p F hE X).IsContinuous
      (fixedFieldHausdorffEtaleTopology X) (semilinearEquivariantEtaleTopology Y) := by
  rw [fixedFieldHausdorffEtaleTopology_eq]
  exact completedGaloisEtaleExtension_isContinuous p F hE X

private theorem semilinearEquivariantQuasiEtale_hasSheafify :
    HasSheafify (semilinearEquivariantQuasiEtaleTopology Y) Coefficients :=
  let T := SemilinearEquivariantQuasiEtaleSite Y
  let _ : Small.{max (u + 1) (v + 1) w} T :=
    small_lift.{max (u + 1) (v + 1), w, max (u + 1) (v + 1)} T
  let _ : LocallySmall.{max (u + 1) (v + 1) w} T :=
    ⟨fun U V => small_lift.{max (u + 1) (v + 1), w, max (u + 1) (v + 1)} (U ⟶ V)⟩
  hasSheafifyEssentiallySmallSite _ Coefficients

/-- Completed scalar extension on quasi-étale module sheaves, by left Kan
extension of presheaves followed by sheafification. -/
def completedGaloisQuasiEtaleModuleInverseImage :
    Sheaf (fixedFieldHausdorffQuasiEtaleTopology X) Coefficients ⥤
      Sheaf (semilinearEquivariantQuasiEtaleTopology Y) Coefficients :=
  letI := semilinearEquivariantQuasiEtale_hasSheafify.{u, v, w} p F X R
  sheafToPresheaf _ _ ⋙ (completedGaloisQuasiEtaleExtension p F hE X).op.lan ⋙
    presheafToSheaf _ _

/-- The completed Galois comparison on sheaves of modules over a fixed
commutative ring, for both étale and quasi-étale topologies. -/
def CompletedGaloisModuleToposComparisonStatement : Prop :=
  (completedGaloisEtaleEquivariantInverseImage.{u, v, w} p F hE X R).IsEquivalence ∧
    (completedGaloisQuasiEtaleModuleInverseImage.{u, v, w} p F hE X R).IsEquivalence

end Langlands.Analytic.SpaceOverField
