import Langlands.Geometry.EtaleFrobeniusOverBase
import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
import Langlands.Shimura.PEL.HarrisKottwitzResidueAutomorphism

/-! # The Frobenius operator in the Lefschetz formula on a place model -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisKottwitz

open NumberField IsDedekindDomain IsLocalRing
open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open Langlands.GaloisRepresentation Langlands.Geometry
open EtaleDerivedSections EtaleInverseImage EtaleDerivedGlobalPullback
open EtaleFrobeniusCorrespondenceLefschetz EtaleAbsoluteFrobenius

universe u wY wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of (HeightOneSpectrum.valuationSubringAtPrime F v)))

local notation "X₀" => placeClosedFibre v f
local notation "Xs" => placeGeometricSpecialFibre v f
local notation "f₀" => placeClosedFibreStructure v f
local notation "pr" => placeGeometricSpecialToClosedFibre v f
local notation "k" => ResidueField (HeightOneSpectrum.valuationSubringAtPrime F v)
local notation "hp" => FiniteField.ringChar_prime k
local notation "e" => FiniteField.frobeniusExponent k

private theorem closedFibreFrobenius_eq_iterate (j : ℕ) :
    End.asHom (End.of (f₀).modelFrobenius ^ j) =
      (X₀).iterateFrobenius hp (Scheme.isOfCharacteristic_of_hom_spec f₀) (e * j) := by
  induction j with
  | zero => rw [pow_zero, End.one_asHom, mul_zero, Scheme.iterateFrobenius_zero]
  | succ j ih =>
    rw [pow_succ', End.mul_asHom, ih, Nat.mul_succ, Scheme.iterateFrobenius_add]
    rfl

variable {R : Type u} [CommRing R] [HasDerivedCategory.{wY} (ModuleSheaf (placeGeometricSpecialFibre v f) R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- The Frobenius coefficient map of the Lefschetz formula on a geometric
special fibre gives the residue action on cohomology. -/
theorem cohomologyPullbackWithCoefficients_placeLefschetzFrobenius
    (G : ModuleSheaf X₀ R) (q j : ℕ) :
    cohomologyPullbackWithCoefficients (placeGeometricSpecialFrobenius v f j) R q
      ((frobeniusCoefficient (𝒪 := R) f₀ pr (placeGeometricSpecialFrobenius v f j)
        j (placeGeometricSpecialFrobenius_closed v f j)).app G) =
      modelCohomologyPullback G q (placeGeometricSpecialMap v f (geometricFrobeniusLift v ^ j))
        (placeGeometricSpecialMap_closed v f (geometricFrobeniusLift v ^ j)) := by
  have h := (placeGeometricSpecialFrobenius_closed v f j).trans
    (congrArg (fun t => pr ≫ t) (closedFibreFrobenius_eq_iterate v f j))
  exact cohomologyPullbackWithCoefficients_frobeniusFromBase pr hp
    (Scheme.isOfCharacteristic_of_hom_spec f₀) (e * j)
    (placeGeometricSpecialFrobenius v f j) (placeGeometricSpecial_char v f)
    (placeGeometricSpecialMap v f (geometricFrobeniusLift v ^ j))
    (placeGeometricSpecialMap_closed v f (geometricFrobeniusLift v ^ j))
    h (placeGeometricSpecialMap_comp_absoluteFrobenius v f j) G q

end Langlands.Shimura.PEL.HarrisKottwitz
