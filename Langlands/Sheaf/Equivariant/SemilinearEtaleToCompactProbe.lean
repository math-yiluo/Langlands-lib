import Langlands.Geometry.Analytic.VaryingFieldEtaleToCompactProbe
import Langlands.Sheaf.Equivariant.SemilinearInverseImage
import Mathlib.CategoryTheory.Sites.Pullback

/-! # Étale sheaves on semilinear compact probes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open Langlands.Analytic.SaturatedAtlasPresentation
  (GroundFieldExtensionEtaleStatement QuasiEtaleCompStatement)
open Langlands.Sheaf.Equivariant

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v z uR

namespace Langlands.Analytic.SpaceOverField

variable {X : SpaceOverField.{u, v}} {G : Type z} [Group G]
  (ρ : G →* Aut X)

/-- Include the étale tests in the quasi-étale tests with the same twists
and the same underlying analytic arrows. -/
def varyingFieldTwistedEtaleToQuasiEtaleSite :
    TwistedOver varyingFieldEtale ρ ⥤ TwistedOver varyingFieldQuasiEtale ρ where
  obj U := ⟨(VaryingFieldEtaleSite.toQuasiEtaleSite X).obj U.obj⟩
  map f := TwistedOver.homMk f.twist f.left f.w
  map_id _ := TwistedOver.hom_ext rfl rfl
  map_comp _ _ := TwistedOver.hom_ext rfl rfl

/-- Continuity passes to the twisted sites since the two ordinary
restrictions form a commuting square. -/
theorem varyingFieldTwistedEtaleToQuasiEtaleSite_isContinuous
    (hμ : VaryingFieldEtaleToCompactProbeContinuityStatement X) :
    (varyingFieldTwistedEtaleToQuasiEtaleSite ρ).IsContinuous
      (varyingFieldTwistedEtaleTopology ρ) (varyingFieldTwistedQuasiEtaleTopology ρ) := by
  let i := VaryingFieldEtaleSite.toQuasiEtaleSite X
  let _ : i.IsContinuous (varyingFieldEtaleTopology X) (varyingFieldQuasiEtaleTopology X) := hμ
  constructor
  intro F
  apply (isSheaf_iff_isSheaf_of_type _ _).1
  apply (TwistedOver.isSheaf_iff_isSheaf_comp (varyingFieldEtaleTopology X) _).2
  have hF := (TwistedOver.isSheaf_iff_isSheaf_comp (varyingFieldQuasiEtaleTopology X) F.obj).1
    F.property
  change Presheaf.IsSheaf _ (i.op ⋙ (TwistedOver.ι varyingFieldQuasiEtale ρ).op ⋙ F.obj)
  exact i.op_comp_isSheaf_of_isSheaf _ _ _ hF

/-- The twisted inclusion is continuous under scalar-extension stability
and quasi-étale composition. -/
theorem varyingFieldTwistedEtaleToQuasiEtaleSite_isContinuous_of_comp
    (h : GroundFieldExtensionEtaleStatement.{u, u, max u v})
    (hcomp : QuasiEtaleCompStatement.{u, max u v} X.field.carrier) :
    (varyingFieldTwistedEtaleToQuasiEtaleSite ρ).IsContinuous
      (varyingFieldTwistedEtaleTopology ρ) (varyingFieldTwistedQuasiEtaleTopology ρ) :=
  varyingFieldTwistedEtaleToQuasiEtaleSite_isContinuous ρ
    (varyingFieldEtaleToCompactProbeContinuity_of_comp X h hcomp)

variable (R : Type (max (u + 1) (v + 1) z uR)) [CommRing R]

local notation "i" => varyingFieldTwistedEtaleToQuasiEtaleSite ρ
local notation "Je" => varyingFieldTwistedEtaleTopology ρ
local notation "Jq" => varyingFieldTwistedQuasiEtaleTopology ρ

private theorem hasLeftKanExtension
    (F : (TwistedOver varyingFieldEtale ρ)ᵒᵖ ⥤ ModuleCat.{max (u + 1) (v + 1) z uR} R) :
    (i).op.HasLeftKanExtension F := by
  let _ : (i).op.HasPointwiseLeftKanExtension F := fun U =>
    let D := CostructuredArrow (i).op U
    let _ : Small.{max (u + 1) (v + 1) z uR} D :=
      small_lift.{max (u + 1) (v + 1) z, uR, max (u + 1) (v + 1) z} D
    let _ : HasColimitsOfShape D AddCommGrpCat.{max (u + 1) (v + 1) z uR} :=
      AddCommGrpCat.hasColimitsOfShape
    (ModuleCat.hasColimitsOfShape (J := D) (R := R)).has_colimit _
  exact Functor.HasLeftKanExtension.mk _ (Functor.pointwiseLeftKanExtensionUnit _ F)

/-- The inverse image `μ^*` sheafifies the left Kan extension along the
inclusion of the twisted étale tests. -/
def semilinearEtaleToCompactProbeInverseImage :
    Sheaf Je (ModuleCat.{max (u + 1) (v + 1) z uR} R) ⥤
      Sheaf Jq (ModuleCat.{max (u + 1) (v + 1) z uR} R) :=
  letI := semilinearTwisted_hasSheafify.{u, v, z, uR} ρ R varyingFieldQuasiEtale Jq
  letI := hasLeftKanExtension.{u, v, z, uR} ρ R
  sheafToPresheaf Je _ ⋙ (i).op.lan ⋙ presheafToSheaf Jq _

variable (hμ : VaryingFieldEtaleToCompactProbeContinuityStatement X)

/-- Restrict a twisted quasi-étale sheaf to the twisted étale tests. -/
def semilinearCompactProbeRestriction :
    Sheaf Jq (ModuleCat.{max (u + 1) (v + 1) z uR} R) ⥤
      Sheaf Je (ModuleCat.{max (u + 1) (v + 1) z uR} R) :=
  letI := varyingFieldTwistedEtaleToQuasiEtaleSite_isContinuous ρ hμ
  (i).sheafPushforwardContinuous _ Je Jq

/-- Change of site is left adjoint to restriction of semilinear sheaves. -/
def semilinearEtaleToCompactProbeAdjunction :
    semilinearEtaleToCompactProbeInverseImage.{u, v, z, uR} ρ R ⊣
      semilinearCompactProbeRestriction.{u, v, z, uR} ρ R hμ :=
  letI := semilinearTwisted_hasSheafify.{u, v, z, uR} ρ R varyingFieldQuasiEtale Jq
  letI := hasLeftKanExtension.{u, v, z, uR} ρ R
  letI := varyingFieldTwistedEtaleToQuasiEtaleSite_isContinuous ρ hμ
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous i _ Je Jq

end Langlands.Analytic.SpaceOverField
