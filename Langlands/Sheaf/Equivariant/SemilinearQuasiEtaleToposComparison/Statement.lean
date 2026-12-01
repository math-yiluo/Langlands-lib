import Langlands.Sheaf.Equivariant.AnalyticEtaleToposComparison.Statement
import Langlands.Sheaf.Equivariant.SemilinearInverseImage

/-! # Quasi-étale comparison for smooth semilinear actions -/

noncomputable section

open CategoryTheory
open Langlands.Sheaf (HasImagePullbacks)
open Langlands.Sheaf.Equivariant.Analytic (OpenQuotientsSmall)

set_option autoImplicit false

universe u v z uR

namespace Langlands.Analytic.SpaceOverField

variable {G : Type z} [Group G] [TopologicalSpace G]
  (X : SemilinearGSpace.{u, v} G)
  (R : Type (max (u + 1) (v + 1) z uR)) [CommRing R]

local notation "J" => varyingFieldTwistedQuasiEtaleTopology X.obj.ρAut
local notation "Jg" => semilinearEquivariantQuasiEtaleTopology X

/-- The inverse image has discrete sections for every admissible lift on a
compact Hausdorff quasi-étale test object. -/
abbrev SemilinearQuasiEtaleInverseImageDiscrete : Prop :=
  ∀ E : Sheaf Jg (ModuleCat.{max (u + 1) (v + 1) z uR} R),
    (semilinearCompactLiftSystem X.obj.ρAut).discreteSheafProperty
      (ModuleCat.{max (u + 1) (v + 1) z uR} R) J
      ((semilinearQuasiEtaleInverseImage.{u, v, z, uR} X R).obj E)

/-- Factor the inverse image through the full subcategory of smooth
quasi-étale sheaves. -/
def semilinearQuasiEtaleDiscreteInverseImage
    (h : SemilinearQuasiEtaleInverseImageDiscrete.{u, v, z, uR} X R) :
    Sheaf Jg (ModuleCat.{max (u + 1) (v + 1) z uR} R) ⥤
      SemilinearQuasiEtaleGSheaf X.obj.ρAut (ModuleCat.{max (u + 1) (v + 1) z uR} R) :=
  ObjectProperty.lift _ (semilinearQuasiEtaleInverseImage.{u, v, z, uR} X R) h

variable (hX : HasImagePullbacks (SemilinearGSpace.forgetOver varyingFieldQuasiEtale X))

/-- Restrict the inverse-image adjunction to smooth semilinear sheaves. -/
def semilinearQuasiEtaleDiscreteInverseImageAdjunction
    (h : SemilinearQuasiEtaleInverseImageDiscrete.{u, v, z, uR} X R) :
    semilinearQuasiEtaleDiscreteInverseImage.{u, v, z, uR} X R h ⊣
      ObjectProperty.ι _ ⋙ semilinearQuasiEtaleInvariantSheaf.{u, v, z, uR} X R hX :=
  (semilinearQuasiEtaleInverseImageAdjunction.{u, v, z, uR} X R hX).restrictFullyFaithful
    (Functor.FullyFaithful.id _) (ObjectProperty.fullyFaithfulι
      ((semilinearCompactLiftSystem X.obj.ρAut).discreteSheafProperty
        (ModuleCat.{max (u + 1) (v + 1) z uR} R) J))
    (Iso.refl _) (Iso.refl _)

/-- Berkovich, Theorem 1.4.2, quasi-étale case for module sheaves and
semilinear actions. With small open-subgroup quotients, the inverse image
is smooth and the unit and counit of the restricted adjunction are invertible. -/
def SemilinearQuasiEtaleGSheafToposComparisonStatement [IsTopologicalGroup G] : Prop :=
  OpenQuotientsSmall.{max u v, z} (G := G) →
    ∃ h : SemilinearQuasiEtaleInverseImageDiscrete.{u, v, z, uR} X R,
      let adj := semilinearQuasiEtaleDiscreteInverseImageAdjunction.{u, v, z, uR} X R hX h
      IsIso adj.unit ∧ IsIso adj.counit

end Langlands.Analytic.SpaceOverField
