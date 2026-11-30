import Langlands.Geometry.Analytic.SemilinearEquivariantQuasiEtaleSite
import Langlands.Sheaf.Equivariant.AnalyticEtaleToposComparison.Statement
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.Pullback

/-! # Change of site on equivariant semilinear tests -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Sheaf.Equivariant.Analytic (OpenQuotientsSmall)

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u v z w

namespace Langlands.Analytic.SpaceOverField

variable {G : Type z} [Group G] [TopologicalSpace G] (X : SemilinearGSpace.{u, v} G)
  (R : Type (max (u + 1) (v + 1) z w)) [CommRing R]

set_option hygiene false in
local notation "M" => ModuleCat.{max (u + 1) (v + 1) z w} R
local notation "i" => SemilinearEquivariantEtaleSite.toQuasiEtaleSite X
local notation "Je" => semilinearEquivariantEtaleTopology X
local notation "Jq" => semilinearEquivariantQuasiEtaleTopology X

private theorem equivariantCompactProbeHasSheafify : HasSheafify Jq M :=
  haveI := essentiallySmallSelf.{w} (SemilinearEquivariantQuasiEtaleSite X)
  hasSheafifyEssentiallySmallSite Jq M

private theorem equivariantChangeOfSiteHasLeftKanExtension
    (F : (SemilinearEquivariantEtaleSite X)ᵒᵖ ⥤ M) :
    (i).op.HasLeftKanExtension F := by
  let _ : (i).op.HasPointwiseLeftKanExtension F := fun U =>
    let D := CostructuredArrow (i).op U
    let _ : Small.{max (u + 1) (v + 1) z w} D :=
      small_lift.{max (u + 1) (v + 1) z, w} D
    let _ : HasColimitsOfShape D AddCommGrpCat.{max (u + 1) (v + 1) z w} :=
      AddCommGrpCat.hasColimitsOfShape
    (ModuleCat.hasColimitsOfShape (J := D) (R := R)).has_colimit _
  exact Functor.HasLeftKanExtension.mk _ (Functor.pointwiseLeftKanExtensionUnit (i).op F)

/-- The inverse image `μ_G^*` is sheafification of left Kan extension
along the inclusion of equivariant étale tests. -/
def semilinearEquivariantEtaleToCompactProbeInverseImage :
    Sheaf Je M ⥤ Sheaf Jq M :=
  haveI := equivariantCompactProbeHasSheafify.{u, v, z, w} X R
  haveI := equivariantChangeOfSiteHasLeftKanExtension.{u, v, z, w} X R
  sheafToPresheaf Je M ⋙ (i).op.lan ⋙ presheafToSheaf Jq M

/-- Direct image for the equivariant change of site is restriction to
equivariant étale tests. -/
def semilinearEquivariantCompactProbeRestriction (hμ : (i).IsContinuous Je Jq) :
    Sheaf Jq M ⥤ Sheaf Je M :=
  letI := hμ
  (i).sheafPushforwardContinuous M Je Jq

/-- The inverse image for the equivariant change of site is left adjoint to
restriction. -/
def semilinearEquivariantEtaleToCompactProbeAdjunction (hμ : (i).IsContinuous Je Jq) :
    semilinearEquivariantEtaleToCompactProbeInverseImage.{u, v, z, w} X R ⊣
      semilinearEquivariantCompactProbeRestriction.{u, v, z, w} X R hμ :=
  haveI := equivariantCompactProbeHasSheafify.{u, v, z, w} X R
  haveI := equivariantChangeOfSiteHasLeftKanExtension.{u, v, z, w} X R
  letI := hμ
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (i) M Je Jq

/-- Equivariant change of site is a morphism of topoi, with fully faithful
inverse image under the open-subgroup quotient size bound. -/
def SemilinearEquivariantEtaleToCompactProbeStatement [IsTopologicalGroup G] : Prop :=
  ∃ hμ : (i).IsContinuous Je Jq,
    PreservesFiniteLimits (semilinearEquivariantEtaleToCompactProbeInverseImage.{u, v, z, w} X R) ∧
      (OpenQuotientsSmall.{max u v, z} (G := G) →
        IsIso (semilinearEquivariantEtaleToCompactProbeAdjunction.{u, v, z, w} X R hμ).unit)

end Langlands.Analytic.SpaceOverField
