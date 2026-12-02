import Langlands.Sheaf.Equivariant.AnalyticEtaleToposComparison.Statement
import Langlands.Sheaf.Equivariant.SemilinearEtaleToCompactProbe

/-! # Étale comparison for smooth semilinear actions -/

noncomputable section

open CategoryTheory
open Langlands.Analytic.SaturatedAtlasPresentation
  (GroundFieldExtensionEtaleStatement QuasiEtaleCompStatement)
open Langlands.Sheaf (HasImagePullbacks)
open Langlands.Sheaf.Equivariant.Analytic (OpenQuotientsSmall)

set_option autoImplicit false

universe u v z uR

namespace Langlands.Analytic.SpaceOverField

variable {G : Type z} [Group G] [TopologicalSpace G]

section SmoothSheaves

variable {Y : SpaceOverField.{u, v}} (ρ : G →* Aut Y)
  (R : Type (max (u + 1) (v + 1) z uR)) [CommRing R]

/-- An étale sheaf is smooth if its change of site to the quasi-étale
topology has discrete sections for the compact-probe lift system. -/
abbrev semilinearEtaleSmoothSheafProperty :
    ObjectProperty (Sheaf (varyingFieldTwistedEtaleTopology ρ)
      (ModuleCat.{max (u + 1) (v + 1) z uR} R)) :=
  fun F => (semilinearCompactLiftSystem ρ).discreteSheafProperty
    (ModuleCat.{max (u + 1) (v + 1) z uR} R) (varyingFieldTwistedQuasiEtaleTopology ρ)
    ((semilinearEtaleToCompactProbeInverseImage.{u, v, z, uR} ρ R).obj F)

/-- The full subcategory of étale sheaves with smooth semilinear action. -/
abbrev SemilinearEtaleGSheaf :=
  (semilinearEtaleSmoothSheafProperty.{u, v, z, uR} ρ R).FullSubcategory

end SmoothSheaves

variable (X : SemilinearGSpace.{u, v} G)
  (R : Type (max (u + 1) (v + 1) z uR)) [CommRing R]

local notation "Jg" => semilinearEquivariantEtaleTopology X

/-- The inverse image of each equivariant étale sheaf is smooth. -/
abbrev SemilinearEtaleInverseImageSmooth : Prop :=
  ∀ E : Sheaf Jg (ModuleCat.{max (u + 1) (v + 1) z uR} R),
    semilinearEtaleSmoothSheafProperty.{u, v, z, uR} X.obj.ρAut R
      ((semilinearEtaleInverseImage.{u, v, z, uR} X R).obj E)

/-- Factor the inverse image through smooth semilinear étale sheaves. -/
def semilinearEtaleSmoothInverseImage
    (h : SemilinearEtaleInverseImageSmooth.{u, v, z, uR} X R) :
    Sheaf Jg (ModuleCat.{max (u + 1) (v + 1) z uR} R) ⥤
      SemilinearEtaleGSheaf.{u, v, z, uR} X.obj.ρAut R :=
  ObjectProperty.lift _ (semilinearEtaleInverseImage.{u, v, z, uR} X R) h

variable (hX : HasImagePullbacks (SemilinearGSpace.forgetOver varyingFieldEtale X))

/-- Restrict the inverse-image and invariant-sections adjunction to the
full subcategory of smooth semilinear étale sheaves. -/
def semilinearEtaleSmoothInverseImageAdjunction
    (h : SemilinearEtaleInverseImageSmooth.{u, v, z, uR} X R) :
    semilinearEtaleSmoothInverseImage.{u, v, z, uR} X R h ⊣
      ObjectProperty.ι _ ⋙ semilinearEtaleInvariantSheaf.{u, v, z, uR} X R hX :=
  (semilinearEtaleInverseImageAdjunction.{u, v, z, uR} X R hX).restrictFullyFaithful
    (Functor.FullyFaithful.id _) (ObjectProperty.fullyFaithfulι
      (semilinearEtaleSmoothSheafProperty.{u, v, z, uR} X.obj.ρAut R))
    (Iso.refl _) (Iso.refl _)

/-- Berkovich's Theorem 1.4.2 for module-valued étale sheaves and semilinear
actions. Assuming continuity of the ordinary change of site and small
open-subgroup quotients, the inverse image is smooth and the restricted
adjunction has invertible unit and counit. -/
def SemilinearEtaleGSheafToposComparisonStatement [IsTopologicalGroup G] : Prop :=
  VaryingFieldEtaleToCompactProbeContinuityStatement X.obj.V →
    OpenQuotientsSmall.{max u v, z} (G := G) →
    ∃ h : SemilinearEtaleInverseImageSmooth.{u, v, z, uR} X R,
      let adj := semilinearEtaleSmoothInverseImageAdjunction.{u, v, z, uR} X R hX h
      IsIso adj.unit ∧ IsIso adj.counit

/-- Apply the étale comparison using scalar-extension stability and
quasi-étale composition to supply the change of site. -/
theorem semilinearEtaleGSheafToposComparison_of_comp [IsTopologicalGroup G]
    (hcmp : SemilinearEtaleGSheafToposComparisonStatement.{u, v, z, uR} X R hX)
    (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
    (hcomp : QuasiEtaleCompStatement.{u, max u v} X.obj.V.field.carrier)
    (hG : OpenQuotientsSmall.{max u v, z} (G := G)) :
    ∃ h : SemilinearEtaleInverseImageSmooth.{u, v, z, uR} X R,
      let adj := semilinearEtaleSmoothInverseImageAdjunction.{u, v, z, uR} X R hX h
      IsIso adj.unit ∧ IsIso adj.counit :=
  hcmp (varyingFieldEtaleToCompactProbeContinuity_of_comp X.obj.V hE hcomp) hG

end Langlands.Analytic.SpaceOverField
