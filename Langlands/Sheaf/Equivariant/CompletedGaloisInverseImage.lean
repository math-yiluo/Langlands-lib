import Langlands.Geometry.Analytic.CompletedGaloisEquivariantSiteContinuity
import Langlands.Sheaf.Equivariant.SemilinearEquivariantEtaleToCompactProbe
import Langlands.Sheaf.Equivariant.SemilinearInverseImage

/-! # Inverse image of étale sheaves along completed scalar extension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open Langlands.Analytic.SaturatedAtlasPresentation (GroundFieldExtensionEtaleStatement etale)

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u v z w

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField

/-- Sheafification of module presheaves on the equivariant étale tests of a
continuous semilinear action, in a module universe containing the spaces,
fields and group. -/
theorem semilinearEquivariantEtale_hasSheafify {G : Type z} [Group G] [TopologicalSpace G]
    (Y : SemilinearGSpace.{u, v} G) (R : Type (max (u + 1) (v + 1) z w)) [CommRing R] :
    HasSheafify (semilinearEquivariantEtaleTopology Y)
      (ModuleCat.{max (u + 1) (v + 1) z w} R) :=
  haveI := essentiallySmallSelf.{w} (SemilinearEquivariantEtaleSite Y)
  hasSheafifyEssentiallySmallSite _ _

variable (p : ℕ) [Fact p.Prime] (F : Type u)
  [NormedField F] [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
  [IsUltrametricDist F] [CompleteSpace F]
  (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
  (X : (fixedFieldHausdorffProperty.{u, v} (of F)).FullSubcategory)
  (R : Type (max (u + 1) (v + 1) w)) [CommRing R]

set_option hygiene false in
local notation "M" => ModuleCat.{max (u + 1) (v + 1) w} R
local notation "E" => completedGaloisSemilinearExtension p F
local notation "e" => completedGaloisEtaleExtension p F hE X
local notation "J₀" => fixedFieldHausdorffTopology etale X
local notation "Jg" => semilinearEquivariantEtaleTopology (Functor.obj (E) X)

/-- Module presheaves on the étale tests over the original field can be left
Kan extended along completed scalar extension. -/
theorem completedGaloisEtaleExtension_hasLeftKanExtension
    (P : (FixedFieldHausdorffSite etale X)ᵒᵖ ⥤ M) :
    (e).op.HasLeftKanExtension P := by
  let _ : (e).op.HasPointwiseLeftKanExtension P := fun U =>
    let D := CostructuredArrow (e).op U
    let _ : Small.{max (u + 1) (v + 1) w} D := small_lift.{max (u + 1) (v + 1), w} D
    let _ : HasColimitsOfShape D AddCommGrpCat.{max (u + 1) (v + 1) w} :=
      AddCommGrpCat.hasColimitsOfShape
    (ModuleCat.hasColimitsOfShape (J := D) (R := R)).has_colimit _
  exact Functor.HasLeftKanExtension.mk _ (Functor.pointwiseLeftKanExtensionUnit (e).op P)

/-- The direct image evaluates an equivariant sheaf on the completed scalar
extensions of the étale tests over the original field. -/
def completedGaloisEtaleDirectImage : Sheaf Jg M ⥤ Sheaf J₀ M :=
  letI := completedGaloisEtaleExtension_isContinuous p F hE X
  (e).sheafPushforwardContinuous M J₀ Jg

/-- The inverse image to the equivariant étale site of the completed scalar
extension is sheafification of left Kan extension along completed scalar
extension of test objects. -/
def completedGaloisEtaleEquivariantInverseImage : Sheaf J₀ M ⥤ Sheaf Jg M :=
  haveI := semilinearEquivariantEtale_hasSheafify.{u, v, u, w} ((E).obj X) R
  haveI := completedGaloisEtaleExtension_hasLeftKanExtension.{u, v, w} p F hE X R
  sheafToPresheaf J₀ M ⋙ (e).op.lan ⋙ presheafToSheaf Jg M

/-- The equivariant inverse image is left adjoint to the direct image. -/
def completedGaloisEtaleEquivariantAdjunction :
    completedGaloisEtaleEquivariantInverseImage.{u, v, w} p F hE X R ⊣
      completedGaloisEtaleDirectImage.{u, v, w} p F hE X R :=
  haveI := semilinearEquivariantEtale_hasSheafify.{u, v, u, w} ((E).obj X) R
  haveI := completedGaloisEtaleExtension_hasLeftKanExtension.{u, v, w} p F hE X R
  letI := completedGaloisEtaleExtension_isContinuous p F hE X
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (e) M J₀ Jg

/-- The inverse image of an étale sheaf to the completed scalar extension,
with its absolute Galois action: a sheaf on the twisted étale site. -/
def completedGaloisEtaleInverseImage :
    Sheaf J₀ M ⥤ Sheaf (varyingFieldTwistedEtaleTopology ((E).obj X).obj.ρAut) M :=
  completedGaloisEtaleEquivariantInverseImage.{u, v, w} p F hE X R ⋙
    semilinearEtaleInverseImage.{u, v, u, w} ((E).obj X) R

/-- The inverse image of an étale sheaf to the twisted compact-probe
quasi-étale site of the completed scalar extension. -/
def completedGaloisCompactProbeInverseImage :
    Sheaf J₀ M ⥤ Sheaf (varyingFieldTwistedQuasiEtaleTopology ((E).obj X).obj.ρAut) M :=
  completedGaloisEtaleEquivariantInverseImage.{u, v, w} p F hE X R ⋙
    semilinearEquivariantEtaleToCompactProbeInverseImage.{u, v, u, w} ((E).obj X) R ⋙
      semilinearQuasiEtaleInverseImage.{u, v, u, w} ((E).obj X) R

end Langlands.Analytic.SpaceOverField
