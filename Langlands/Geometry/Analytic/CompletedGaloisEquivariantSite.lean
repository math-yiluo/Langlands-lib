import Langlands.Geometry.Analytic.CompatibleGroundFieldExtensionProperties
import Langlands.Geometry.Analytic.CompletedGaloisAffinoidContinuity
import Langlands.Geometry.Analytic.CompletedGaloisEquivariantFunctor
import Langlands.Geometry.Analytic.SemilinearEquivariantQuasiEtaleSite

/-! # Completed scalar extension on equivariant analytic test objects -/

noncomputable section

open CategoryTheory
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor)
open Langlands.Analytic.SaturatedAtlasPresentation (GroundFieldExtensionEtaleStatement etale
  quasiEtale)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField

/-- A compatible analytic presentation whose underlying space is Hausdorff. -/
def fixedFieldHausdorffProperty (K : CompleteUltrametricField.{u}) :
    ObjectProperty K.CompatibleAnalyticCategory.{u, v} :=
  fun X => T2Space (K.underlyingSpace.obj X)

/-- Hausdorff objects over `X` satisfying the given property on saturated
presentations, with analytic triangles over the fixed field. -/
abbrev FixedFieldHausdorffSite {K : CompleteUltrametricField.{u}}
    (P : MorphismProperty (SaturatedAtlasPresentation.LocalizedCategory.{u, max u v, max u v}
      (K := K.carrier)))
    (X : (fixedFieldHausdorffProperty.{u, v} K).FullSubcategory) :=
  (P.inverseImage ((fixedFieldHausdorffProperty K).ι ⋙ localizedSaturationFunctor)).Over ⊤ X

variable (p : ℕ) [Fact p.Prime] (F : Type u)
  [NormedField F] [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
  [IsUltrametricDist F] [CompleteSpace F]

/-- The compact affinoid tests for the completed Galois action on every
Hausdorff analytic space over the original field. -/
def CompletedGaloisAffinoidContinuityStatement : Prop :=
  ∀ X : (fixedFieldHausdorffProperty.{u, v} (of F)).FullSubcategory,
    IsContinuousSemilinearAction (completedGaloisAnalyticAction p F X.obj)

/-- The compact affinoid tests hold for the completed absolute Galois action. -/
theorem completedGaloisAffinoidContinuity :
    CompletedGaloisAffinoidContinuityStatement.{u, v} p F :=
  fun X => isContinuousSemilinearAction_completedGaloisAnalyticAction p F X.obj

/-- Completed scalar extension lifted to the continuous semilinear category. -/
def completedGaloisSemilinearExtension :
    (fixedFieldHausdorffProperty.{u, v} (of F)).FullSubcategory ⥤
      SemilinearGSpace.{u, v} (Field.absoluteGaloisGroup F) :=
  ObjectProperty.lift _
    ((fixedFieldHausdorffProperty (of F)).ι ⋙ completedGaloisEquivariantScalarExtension p F)
    (fun X => by
      refine ⟨t2Space_localizedExtend (completedFieldEmbedding p F) X.obj X.property, ?_⟩
      change IsContinuousSemilinearAction ((completedGaloisEquivariantScalarExtension
        p F).obj X.obj).ρAut
      rw [completedGaloisEquivariantScalarExtension_ρAut]
      exact completedGaloisAffinoidContinuity p F X)

variable (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
  (X : (fixedFieldHausdorffProperty.{u, v} (of F)).FullSubcategory)

local notation "E" => completedGaloisSemilinearExtension p F

/-- Extend an étale arrow to the completed algebraic closure together with
its absolute Galois action. -/
def completedGaloisEtaleExtension :
    FixedFieldHausdorffSite etale X ⥤ SemilinearEquivariantEtaleSite ((E).obj X) :=
  MorphismProperty.Comma.lift
    (MorphismProperty.Over.forget _ ⊤ X ⋙ Over.post E)
    (fun U => varyingFieldEtale_fixedFieldMap _
      ((localizedExtend_etale_quasiEtale (completedFieldEmbedding p F) hE U.hom.hom).1 U.prop))
    (fun _ => trivial) (fun _ => trivial)

/-- Extend a quasi-étale arrow to the completed algebraic closure together
with its absolute Galois action. -/
def completedGaloisQuasiEtaleExtension :
    FixedFieldHausdorffSite quasiEtale X ⥤ SemilinearEquivariantQuasiEtaleSite ((E).obj X) :=
  MorphismProperty.Comma.lift
    (MorphismProperty.Over.forget _ ⊤ X ⋙ Over.post E)
    (fun U => varyingFieldQuasiEtale_fixedFieldMap _
      ((localizedExtend_etale_quasiEtale (completedFieldEmbedding p F) hE U.hom.hom).2 U.prop))
    (fun _ => trivial) (fun _ => trivial)

end Langlands.Analytic.SpaceOverField
