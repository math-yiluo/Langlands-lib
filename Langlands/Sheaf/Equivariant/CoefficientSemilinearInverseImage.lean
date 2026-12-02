import Langlands.Geometry.Analytic.CoefficientSemilinearEtaleContinuity
import Langlands.Sheaf.Equivariant.CompletedGaloisInverseImage

/-! # Inverse image of étale sheaves along scalar extension with a coefficient action -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open Langlands.Analytic.SaturatedAtlasPresentation (GroundFieldExtensionEtaleStatement etale)

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u v z w

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField

variable {K L : CompleteUltrametricField.{u}} (e : K ⟶ L)
  (hc : CoefficientActionContinuityStatement.{u, v, z})
  (G : Type z) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (φ : G →* CoefficientAutomorphisms e)
  (hφ : ∀ a : L, Continuous fun g : G => coefficientFieldMap (φ g) a)
  (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
  (X : (fixedFieldHausdorffProperty.{u, v} K).FullSubcategory)
  (R : Type (max (u + 1) (v + 1) z w)) [CommRing R]

set_option hygiene false in
local notation "M" => ModuleCat.{max (u + 1) (v + 1) z w} R
local notation "E" => coefficientSemilinearExtension e hc G φ hφ
local notation "ε" => coefficientEtaleExtension e hc G φ hφ hE X
local notation "J₀" => fixedFieldHausdorffTopology etale X
local notation "Jg" => semilinearEquivariantEtaleTopology (Functor.obj (E) X)

/-- Module presheaves on the étale tests over `K` can be left Kan extended
along scalar extension with the coefficient action. -/
theorem coefficientEtaleExtension_hasLeftKanExtension
    (P : (FixedFieldHausdorffSite etale X)ᵒᵖ ⥤ M) :
    (ε).op.HasLeftKanExtension P := by
  let _ : (ε).op.HasPointwiseLeftKanExtension P := fun U =>
    let D := CostructuredArrow (ε).op U
    let _ : Small.{max (u + 1) (v + 1) z w} D := small_lift.{max (u + 1) (v + 1), max z w} D
    let _ : HasColimitsOfShape D AddCommGrpCat.{max (u + 1) (v + 1) z w} :=
      AddCommGrpCat.hasColimitsOfShape
    (ModuleCat.hasColimitsOfShape (J := D) (R := R)).has_colimit _
  exact Functor.HasLeftKanExtension.mk _ (Functor.pointwiseLeftKanExtensionUnit (ε).op P)

/-- The direct image evaluates an equivariant sheaf on the scalar extensions
of the étale tests over `K`. -/
def coefficientEtaleDirectImage : Sheaf Jg M ⥤ Sheaf J₀ M :=
  letI := coefficientEtaleExtension_isContinuous e hc G φ hφ hE X
  (ε).sheafPushforwardContinuous M J₀ Jg

/-- The inverse image to the equivariant étale site of the scalar extension:
sheafification of left Kan extension along scalar extension of test objects. -/
def coefficientEtaleEquivariantInverseImage : Sheaf J₀ M ⥤ Sheaf Jg M :=
  haveI := semilinearEquivariantEtale_hasSheafify.{u, v, z, w} ((E).obj X) R
  haveI := coefficientEtaleExtension_hasLeftKanExtension.{u, v, z, w} e hc G φ hφ hE X R
  sheafToPresheaf J₀ M ⋙ (ε).op.lan ⋙ presheafToSheaf Jg M

/-- The equivariant inverse image is left adjoint to the direct image. -/
def coefficientEtaleEquivariantAdjunction :
    coefficientEtaleEquivariantInverseImage.{u, v, z, w} e hc G φ hφ hE X R ⊣
      coefficientEtaleDirectImage.{u, v, z, w} e hc G φ hφ hE X R :=
  haveI := semilinearEquivariantEtale_hasSheafify.{u, v, z, w} ((E).obj X) R
  haveI := coefficientEtaleExtension_hasLeftKanExtension.{u, v, z, w} e hc G φ hφ hE X R
  letI := coefficientEtaleExtension_isContinuous e hc G φ hφ hE X
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (ε) M J₀ Jg

/-- The inverse image of an étale sheaf on `X` to the twisted étale site of
its scalar extension along `e`, for the coefficient action of `G`. -/
def coefficientEtaleInverseImage :
    Sheaf J₀ M ⥤ Sheaf (varyingFieldTwistedEtaleTopology ((E).obj X).obj.ρAut) M :=
  coefficientEtaleEquivariantInverseImage.{u, v, z, w} e hc G φ hφ hE X R ⋙
    semilinearEtaleInverseImage.{u, v, z, w} ((E).obj X) R

/-- The inverse image of an étale sheaf on `X` to the twisted compact-probe
quasi-étale site of its scalar extension along `e`. -/
def coefficientCompactProbeInverseImage :
    Sheaf J₀ M ⥤ Sheaf (varyingFieldTwistedQuasiEtaleTopology ((E).obj X).obj.ρAut) M :=
  coefficientEtaleEquivariantInverseImage.{u, v, z, w} e hc G φ hφ hE X R ⋙
    semilinearEquivariantEtaleToCompactProbeInverseImage.{u, v, z, w} ((E).obj X) R ⋙
      semilinearQuasiEtaleInverseImage.{u, v, z, w} ((E).obj X) R

end Langlands.Analytic.SpaceOverField
