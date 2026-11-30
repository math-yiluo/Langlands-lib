import Langlands.Geometry.Analytic.SemilinearCompactProbeSheaves
import Langlands.Geometry.Analytic.SemilinearEquivariantQuasiEtaleSite
import Langlands.Geometry.Analytic.SemilinearNaturalAction
import Langlands.Sheaf.Equivariant.NaturalActionInverseImage
import Langlands.Sheaf.ImagePullbackContinuity
import Mathlib.CategoryTheory.Sites.Equivalence

/-! # Quasi-étale and étale inverse image for a semilinear action -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open Langlands.Sheaf (HasImagePullbacks)
open Langlands.Sheaf.Equivariant

set_option autoImplicit false

universe u v z uR

namespace Langlands.Analytic.SpaceOverField

/-- Sheafification on the twisted site in a module universe containing the
spaces, fields and group. -/
theorem semilinearTwisted_hasSheafify {G : Type z} [Group G]
    {Y : SpaceOverField.{u, v}} (ρ : G →* Aut Y)
    (R : Type (max (u + 1) (v + 1) z uR)) [CommRing R]
    (P : MorphismProperty SpaceOverField.{u, v})
    (J : GrothendieckTopology (TwistedOver P ρ)) :
    HasSheafify J (ModuleCat.{max (u + 1) (v + 1) z uR} R) := by
  let T := TwistedOver P ρ
  let _ : Small.{max (u + 1) (v + 1) z uR} T :=
    small_lift.{max (u + 1) (v + 1), max z uR, max (u + 1) (v + 1)} T
  let _ : LocallySmall.{max (u + 1) (v + 1) z uR} T :=
    ⟨fun U V => small_lift.{max (u + 1) (v + 1) z, uR, max (u + 1) (v + 1) z} (U ⟶ V)⟩
  exact hasSheafifyEssentiallySmallSite J (ModuleCat.{max (u + 1) (v + 1) z uR} R)

variable {G : Type z} [Group G] [TopologicalSpace G]
  (X : SemilinearGSpace.{u, v} G)
  (R : Type (max (u + 1) (v + 1) z uR)) [CommRing R]

/-- The comma categories indexing the inverse image have module colimits
in a universe containing the spaces, fields and group. -/
theorem semilinearInflation_hasPointwiseLeftKanExtension
    (P : MorphismProperty SpaceOverField.{u, v})
    (F : (SemilinearGSpace.Over P X × SingleObj Gᵐᵒᵖ)ᵒᵖ ⥤
      ModuleCat.{max (u + 1) (v + 1) z uR} R) :
    (semilinearNaturalAction P X).inflation.op.HasPointwiseLeftKanExtension F := fun U =>
  let D := CostructuredArrow (semilinearNaturalAction P X).inflation.op U
  let _ : Small.{max (u + 1) (v + 1) z uR} D :=
    small_lift.{max (u + 1) (v + 1) z, uR, max (u + 1) (v + 1) z} D
  let _ : HasColimitsOfShape D AddCommGrpCat.{max (u + 1) (v + 1) z uR} :=
    AddCommGrpCat.hasColimitsOfShape
  (ModuleCat.hasColimitsOfShape (J := D) (R := R)).has_colimit _

/-- Module presheaves can be left Kan extended along the inflation of a
semilinear natural action. -/
theorem semilinearInflation_hasLeftKanExtension
    (P : MorphismProperty SpaceOverField.{u, v})
    (F : (SemilinearGSpace.Over P X × SingleObj Gᵐᵒᵖ)ᵒᵖ ⥤
      ModuleCat.{max (u + 1) (v + 1) z uR} R) :
    (semilinearNaturalAction P X).inflation.op.HasLeftKanExtension F := by
  let _ := semilinearInflation_hasPointwiseLeftKanExtension.{u, v, z, uR} X R P F
  exact Functor.HasLeftKanExtension.mk _ (Functor.pointwiseLeftKanExtensionUnit _ F)

section QuasiEtale

local notation "J" => varyingFieldTwistedQuasiEtaleTopology X.obj.ρAut
local notation "Jg" => semilinearEquivariantQuasiEtaleTopology X

/-- Forgetting the semilinear action is continuous under the image-pullback
condition for the underlying quasi-étale test arrows. -/
theorem semilinearToQuasiEtaleSite_isContinuous
    (hX : HasImagePullbacks (SemilinearGSpace.forgetOver varyingFieldQuasiEtale X)) :
    (SemilinearGSpace.forgetOver varyingFieldQuasiEtale X).IsContinuous Jg
      (varyingFieldQuasiEtaleTopology X.obj.V) := by
  let F := SemilinearGSpace.forgetOver varyingFieldQuasiEtale X
  let K := varyingFieldQuasiEtaleTopology X.obj.V
  have hK : K.toPrecoverage.toGrothendieck = K := by
    refine le_antisymm K.toGrothendieck_toPrecoverage_le ?_
    intro U S hS
    rw [← Sieve.generate_sieve S]
    exact Precoverage.generate_mem_toGrothendieck ((K.arrows_mem_toPrecoverage_iff S).2 hS)
  change F.IsContinuous (K.toPrecoverage.comap F).toGrothendieck K
  simpa only [hK] using
    hX.isContinuous (K.toPrecoverage.comap F) K.toPrecoverage (fun _ _ h => h)

/-- From equivariant test objects to twisted ordinary test objects the
comparison functor is continuous. -/
theorem semilinearQuasiEtaleToTwisted_isContinuous
    (hX : HasImagePullbacks (SemilinearGSpace.forgetOver varyingFieldQuasiEtale X)) :
    (semilinearToTwisted varyingFieldQuasiEtale X).IsContinuous Jg J := by
  let K := varyingFieldQuasiEtaleTopology X.obj.V
  let _ := semilinearToQuasiEtaleSite_isContinuous X hX
  change (SemilinearGSpace.forgetOver varyingFieldQuasiEtale X ⋙
    TwistedOver.ι varyingFieldQuasiEtale X.obj.ρAut).IsContinuous Jg
      (TwistedOver.twistedTopology X.obj.ρAut K)
  exact Functor.isContinuous_comp _ _ _ K _

/-- The inverse image is sheafification of left Kan extension along the
inflation of the semilinear natural action. -/
def semilinearQuasiEtaleInverseImage :
    Sheaf Jg (ModuleCat.{max (u + 1) (v + 1) z uR} R) ⥤
      Sheaf J (ModuleCat.{max (u + 1) (v + 1) z uR} R) :=
  letI := semilinearInflation_hasLeftKanExtension.{u, v, z, uR} X R varyingFieldQuasiEtale
  letI := semilinearTwisted_hasSheafify.{u, v, z, uR} X.obj.ρAut R varyingFieldQuasiEtale J
  (semilinearNaturalAction varyingFieldQuasiEtale X).sheafInverseImageFunctor R J Jg

variable (hX : HasImagePullbacks (SemilinearGSpace.forgetOver varyingFieldQuasiEtale X))

/-- The sheaf of invariant sections, given by the sections over each
underlying test object fixed under the full acting group. -/
def semilinearQuasiEtaleInvariantSheaf :
    Sheaf J (ModuleCat.{max (u + 1) (v + 1) z uR} R) ⥤
      Sheaf Jg (ModuleCat.{max (u + 1) (v + 1) z uR} R) :=
  letI := semilinearQuasiEtaleToTwisted_isContinuous X hX
  (semilinearNaturalAction varyingFieldQuasiEtale X).sheafInvariantSheafFunctor R J Jg

/-- The semilinear inverse image is left adjoint to invariant sections. -/
def semilinearQuasiEtaleInverseImageAdjunction :
    semilinearQuasiEtaleInverseImage.{u, v, z, uR} X R ⊣
      semilinearQuasiEtaleInvariantSheaf.{u, v, z, uR} X R hX :=
  letI := semilinearInflation_hasLeftKanExtension.{u, v, z, uR} X R varyingFieldQuasiEtale
  letI := semilinearTwisted_hasSheafify.{u, v, z, uR} X.obj.ρAut R varyingFieldQuasiEtale J
  letI := semilinearQuasiEtaleToTwisted_isContinuous X hX
  (semilinearNaturalAction varyingFieldQuasiEtale X).sheafInverseImageAdjunction R J Jg

end QuasiEtale

section Etale

local notation "J" => varyingFieldTwistedEtaleTopology X.obj.ρAut
local notation "Jg" => semilinearEquivariantEtaleTopology X

/-- Jointly surjective equivariant families are jointly surjective after
forgetting the action. Image pullbacks give continuity for the generated sites. -/
theorem semilinearToEtaleSite_isContinuous
    (hX : HasImagePullbacks (SemilinearGSpace.forgetOver varyingFieldEtale X)) :
    (SemilinearGSpace.forgetOver varyingFieldEtale X).IsContinuous Jg
      (varyingFieldEtaleTopology X.obj.V) :=
  hX.isContinuous (semilinearEquivariantEtalePrecoverage X)
    (varyingFieldEtalePrecoverage X.obj.V) (fun _ _ h => h)

/-- The functor from equivariant to twisted étale test objects is continuous
under the image-pullback condition. -/
theorem semilinearEtaleToTwisted_isContinuous
    (hX : HasImagePullbacks (SemilinearGSpace.forgetOver varyingFieldEtale X)) :
    (semilinearToTwisted varyingFieldEtale X).IsContinuous Jg J := by
  let K := varyingFieldEtaleTopology X.obj.V
  let _ := semilinearToEtaleSite_isContinuous X hX
  change (SemilinearGSpace.forgetOver varyingFieldEtale X ⋙
    TwistedOver.ι varyingFieldEtale X.obj.ρAut).IsContinuous Jg
      (TwistedOver.twistedTopology X.obj.ρAut K)
  exact Functor.isContinuous_comp _ _ _ K _

/-- The étale inverse image is sheafification of left Kan extension along the
inflation of the natural action on the equivariant étale tests. -/
def semilinearEtaleInverseImage :
    Sheaf Jg (ModuleCat.{max (u + 1) (v + 1) z uR} R) ⥤
      Sheaf J (ModuleCat.{max (u + 1) (v + 1) z uR} R) :=
  letI := semilinearInflation_hasLeftKanExtension.{u, v, z, uR} X R varyingFieldEtale
  letI := semilinearTwisted_hasSheafify.{u, v, z, uR} X.obj.ρAut R varyingFieldEtale J
  (semilinearNaturalAction varyingFieldEtale X).sheafInverseImageFunctor R J Jg

variable (hX : HasImagePullbacks (SemilinearGSpace.forgetOver varyingFieldEtale X))

/-- The sheaf of invariant sections on equivariant étale tests. -/
def semilinearEtaleInvariantSheaf :
    Sheaf J (ModuleCat.{max (u + 1) (v + 1) z uR} R) ⥤
      Sheaf Jg (ModuleCat.{max (u + 1) (v + 1) z uR} R) :=
  letI := semilinearEtaleToTwisted_isContinuous X hX
  (semilinearNaturalAction varyingFieldEtale X).sheafInvariantSheafFunctor R J Jg

/-- The semilinear étale inverse image is left adjoint to invariant sections. -/
def semilinearEtaleInverseImageAdjunction :
    semilinearEtaleInverseImage.{u, v, z, uR} X R ⊣
      semilinearEtaleInvariantSheaf.{u, v, z, uR} X R hX :=
  letI := semilinearInflation_hasLeftKanExtension.{u, v, z, uR} X R varyingFieldEtale
  letI := semilinearTwisted_hasSheafify.{u, v, z, uR} X.obj.ρAut R varyingFieldEtale J
  letI := semilinearEtaleToTwisted_isContinuous X hX
  (semilinearNaturalAction varyingFieldEtale X).sheafInverseImageAdjunction R J Jg

end Etale

end Langlands.Analytic.SpaceOverField
