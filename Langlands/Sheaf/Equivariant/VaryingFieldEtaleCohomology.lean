import Langlands.Geometry.Analytic.GroundFieldChangingEtaleSite
import Langlands.Sheaf.Equivariant.TwistedRepCohomology
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-! # Étale cohomology with semilinear actions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Analytic
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor)
open Langlands.Analytic.SaturatedAtlasPresentation (etale_of_isIso)
open Langlands.Cohomology
open Langlands.Sheaf.Equivariant Langlands.Sheaf.Equivariant.TwistedOver

universe u v z w

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Analytic.SpaceOverField

instance varyingFieldEtale_containsIdentities : (varyingFieldEtale.{u, v}).ContainsIdentities where
  id_mem X := by
    have hid : fixedFieldMap (K := X.field) (𝟙 X.space) = 𝟙 X := by
      change (Pseudofunctor.CoGrothendieck.ι scalarExtensionPseudofunctor (op X.field)).map
        (𝟙 X.space) = 𝟙 X
      exact (Pseudofunctor.CoGrothendieck.ι scalarExtensionPseudofunctor
        (op X.field)).map_id X.space
    rw [← hid]
    exact varyingFieldEtale_fixedFieldMap _ (etale_of_isIso _)

variable (X : SpaceOverField.{u, v})
  {G : Type z} [Group G] (ρ : G →* Aut X)
  (R : Type (max (u + 1) (v + 1) w)) [CommRing R]

set_option hygiene false in
local notation "Coefficients" => ModuleCat.{max (u + 1) (v + 1) w} R

private theorem etaleSite_essentiallySmall :
    EssentiallySmall.{max (u + 1) (v + 1) w} (VaryingFieldEtaleSite X) := by
  let : Small.{max (u + 1) (v + 1) w} (VaryingFieldEtaleSite X) :=
    small_lift.{max (u + 1) (v + 1), w, max (u + 1) (v + 1)} _
  let : LocallySmall.{max (u + 1) (v + 1) w} (VaryingFieldEtaleSite X) :=
    ⟨fun _ _ => small_lift.{max (u + 1) (v + 1), w, max (u + 1) (v + 1)} _⟩
  exact essentiallySmall_of_small_of_locallySmall _

variable [Small.{max (u + 1) (v + 1) w} G]

private theorem twistedEtaleSite_locallySmall :
    LocallySmall.{max (u + 1) (v + 1) w} (TwistedOver varyingFieldEtale ρ) where
  hom_small U V := by
    have : Small.{max (u + 1) (v + 1) w} (U.obj.left ⟶ V.obj.left) :=
      small_lift.{max (u + 1) (v + 1), w, max (u + 1) (v + 1)} _
    exact small_of_injective (f := fun f : TwistedOver.Hom U V => (f.twist, f.left))
      fun f g h => TwistedOver.Hom.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private theorem twistedEtaleSite_essentiallySmall :
    EssentiallySmall.{max (u + 1) (v + 1) w} (TwistedOver varyingFieldEtale ρ) := by
  let := twistedEtaleSite_locallySmall.{u, v, z, w} X ρ
  let : Small.{max (u + 1) (v + 1) w} (TwistedOver varyingFieldEtale ρ) :=
    small_lift.{max (u + 1) (v + 1), w, max (u + 1) (v + 1)} _
  exact essentiallySmall_of_small_of_locallySmall _

private theorem etaleSite_hasSheafify :
    HasSheafify (varyingFieldEtaleTopology X) Coefficients :=
  haveI := etaleSite_essentiallySmall.{u, v, w} X
  hasSheafifyEssentiallySmallSite _ _

private theorem etaleSite_enoughInjectives :
    EnoughInjectives (Sheaf (varyingFieldEtaleTopology X) Coefficients) :=
  haveI := etaleSite_essentiallySmall.{u, v, w} X
  haveI : LocallySmall.{max (u + 1) (v + 1) w} (VaryingFieldEtaleSite X) :=
    ⟨fun _ _ => small_lift.{max (u + 1) (v + 1), w, max (u + 1) (v + 1)} _⟩
  haveI : ∀ Y : (VaryingFieldEtaleSite X)ᵒᵖ, HasLimitsOfShape
    (StructuredArrow Y (equivSmallModel.{max (u + 1) (v + 1) w}
      (VaryingFieldEtaleSite X)).inverse.op) Coefficients :=
    fun _ => hasLimitsOfShape_of_essentiallySmall.{max (u + 1) (v + 1) w} _ _
  haveI := Sheaf.isGrothendieckAbelian_of_essentiallySmall.{max (u + 1) (v + 1) w}
    (varyingFieldEtaleTopology X) Coefficients
  haveI := etaleSite_hasSheafify X R
  IsGrothendieckAbelian.enoughInjectives

private theorem twistedEtaleSite_hasSheafify :
    HasSheafify (twistedTopology ρ (varyingFieldEtaleTopology X)) Coefficients :=
  haveI := twistedEtaleSite_essentiallySmall.{u, v, z, w} X ρ
  hasSheafifyEssentiallySmallSite _ _

private theorem twistedEtaleSite_enoughInjectives :
    EnoughInjectives (Sheaf (twistedTopology ρ (varyingFieldEtaleTopology X)) Coefficients) :=
  haveI := twistedEtaleSite_essentiallySmall.{u, v, z, w} X ρ
  haveI := twistedEtaleSite_locallySmall.{u, v, z, w} X ρ
  haveI : ∀ Y : (TwistedOver varyingFieldEtale ρ)ᵒᵖ, HasLimitsOfShape
    (StructuredArrow Y (equivSmallModel.{max (u + 1) (v + 1) w}
      (TwistedOver varyingFieldEtale ρ)).inverse.op) Coefficients :=
    fun _ => hasLimitsOfShape_of_essentiallySmall.{max (u + 1) (v + 1) w} _ _
  haveI := Sheaf.isGrothendieckAbelian_of_essentiallySmall.{max (u + 1) (v + 1) w}
    (twistedTopology ρ (varyingFieldEtaleTopology X)) Coefficients
  haveI := twistedEtaleSite_hasSheafify X ρ R
  IsGrothendieckAbelian.enoughInjectives

private theorem etaleSite_hasPointwiseRightKanExtension
    (F : (VaryingFieldEtaleSite X)ᵒᵖ ⥤ Coefficients) :
    (ι varyingFieldEtale ρ).op.HasPointwiseRightKanExtension F := fun Y =>
  haveI := etaleSite_essentiallySmall.{u, v, w} X
  haveI := twistedEtaleSite_locallySmall.{u, v, z, w} X ρ
  haveI := hasLimitsOfShape_of_essentiallySmall.{max (u + 1) (v + 1) w}
    (StructuredArrow Y (ι varyingFieldEtale ρ).op) Coefficients
  inferInstance

/-- Derived global sections of the twisted étale site with the action retained. -/
def varyingFieldEtaleCohomologyRep (q : ℕ) :
    Sheaf (varyingFieldTwistedEtaleTopology ρ) Coefficients ⥤
      Rep.{max (u + 1) (v + 1) w} R G :=
  haveI := twistedEtaleSite_hasSheafify X ρ R
  haveI := twistedEtaleSite_enoughInjectives X ρ R
  sheafGlobalRepDerived (ρ := ρ) (varyingFieldEtaleTopology X) R q

/-- The cohomology of the restriction, computed on the underlying site. -/
def varyingFieldEtaleRestrictionCohomology (q : ℕ) :
    Sheaf (varyingFieldTwistedEtaleTopology ρ) Coefficients ⥤ Coefficients :=
  haveI := etaleSite_hasSheafify X R
  haveI := etaleSite_enoughInjectives X R
  restriction ρ (varyingFieldEtaleTopology X) Coefficients ⋙
    sectionsDerived (varyingFieldEtaleTopology X) R (base varyingFieldEtale ρ).obj q

/-- Forgetting the abstract group action gives the ordinary cohomology of the
restriction to the varying-field étale site. -/
def varyingFieldEtaleCohomologyForgetIso (q : ℕ) :
    varyingFieldEtaleCohomologyRep X ρ R q ⋙
      forget₂ (Rep.{max (u + 1) (v + 1) w} R G) Coefficients ≅
    varyingFieldEtaleRestrictionCohomology X ρ R q :=
  haveI := etaleSite_hasSheafify X R
  haveI := etaleSite_enoughInjectives X R
  haveI := twistedEtaleSite_hasSheafify X ρ R
  haveI := twistedEtaleSite_enoughInjectives X ρ R
  haveI := etaleSite_hasPointwiseRightKanExtension X ρ R
  haveI := discrete_hasColimitsOfShape.{max (u + 1) (v + 1) w} (G := G) R
  haveI := discrete_hasExactColimitsOfShape.{max (u + 1) (v + 1) w} (G := G) R
  restrictionGlobalCohomologyIso (ρ := ρ) (varyingFieldEtaleTopology X) R q

end Langlands.Analytic.SpaceOverField
