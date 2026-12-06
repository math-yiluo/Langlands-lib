import Langlands.Geometry.EtaleAbsoluteFrobeniusCohomology
import Langlands.Shimura.PEL.HarrisKottwitzSpecialFrobenius

/-!
# Geometric Frobenius on the cohomology of a place model

On the geometric special fibre, pullback along the base-changed power of closed-fibre
Frobenius gives the same cohomology operator as the residue action of geometric Frobenius,
with the coefficient comparison induced by the factorization of the scheme maps.
-/

noncomputable section

universe u wX wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField IsDedekindDomain IsLocalRing
open Langlands.GaloisRepresentation Langlands.Cohomology.EtaleBaseChangeFiniteLevel
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
  EtaleAbsoluteFrobenius

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisKottwitz

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of (HeightOneSpectrum.valuationSubringAtPrime F v)))
  {R : Type u} [CommRing R] (G : ModuleSheaf X R)

local notation "Xs" => placeGeometricSpecialFibre v f
local notation "pS" => placeGeometricSpecialProjection v f
local notation "absFrob" j:max => placeGeometricSpecialAbsoluteFrobenius v f j
local notation "resFrob" j:max => placeGeometricSpecialMap v f (geometricFrobeniusLift v ^ j)
local notation "relFrob" j:max => placeGeometricSpecialFrobenius v f j
local notation "k" => ResidueField (HeightOneSpectrum.valuationSubringAtPrime F v)

private def absoluteCoefficientIso (j : ℕ) :
    inverseImage (absFrob j) R ≅ 𝟭 (ModuleSheaf Xs R) :=
  inverseImageFrobeniusIso (FiniteField.ringChar_prime k) (placeGeometricSpecial_char v f)
    (FiniteField.frobeniusExponent k * j) R

/-- Coefficients for the Frobenius power of the closed fibre, after base change to the
geometric special fibre. The coefficient isomorphism uses absolute Frobenius and the
invariance of the pulled-back model coefficients under the residue action. -/
def placeGeometricSpecialFrobeniusCoefficientIso (j : ℕ) :
    (inverseImage (relFrob j) R).obj ((inverseImage pS R).obj G) ≅
      (inverseImage pS R).obj G :=
  ((inverseImageCongr R (placeGeometricSpecialMap_comp_absoluteFrobenius v f j)).symm.app _) ≪≫
    ((inverseImageComp R (absFrob j) (resFrob j)).symm.app _) ≪≫
    (inverseImage (resFrob j) R).mapIso ((absoluteCoefficientIso v f j).app _) ≪≫
    (projectionInverseImageIso R pS pS (resFrob j)
      (placeGeometricSpecialMap_over v f (geometricFrobeniusLift v ^ j))).app G

variable [HasDerivedCategory.{wX} (ModuleSheaf (placeGeometricSpecialFibre v f) R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- The residue action of a power of geometric Frobenius on model cohomology is pullback
along the corresponding base-changed closed-fibre Frobenius power. -/
theorem modelCohomologyPullback_geometricFrobenius (n j : ℕ) :
    modelCohomologyPullback G n (resFrob j)
        (placeGeometricSpecialMap_over v f (geometricFrobeniusLift v ^ j)) =
      cohomologyPullbackWithCoefficients (relFrob j) R n
        (placeGeometricSpecialFrobeniusCoefficientIso v f G j).hom := by
  let E := (inverseImage pS R).obj G
  let α := (absoluteCoefficientIso (R := R) v f j).hom.app E
  let β := (projectionInverseImageIso R pS pS (resFrob j)
    (placeGeometricSpecialMap_over v f (geometricFrobeniusLift v ^ j))).hom.app G
  have hAbs : cohomologyPullbackWithCoefficients (absFrob j) R n α = 𝟙 _ :=
    cohomologyPullbackWithCoefficients_frobenius (FiniteField.ringChar_prime k)
      (placeGeometricSpecial_char v f) (FiniteField.frobeniusExponent k * j) R n E
  have h := cohomologyPullbackWithCoefficients_comp R (absFrob j) (resFrob j) n α β
  rw [hAbs, Category.id_comp,
    cohomologyPullbackWithCoefficients_congr R (placeGeometricSpecialMap_comp_absoluteFrobenius v f j)]
    at h
  exact h

end Langlands.Shimura.PEL.HarrisKottwitz
