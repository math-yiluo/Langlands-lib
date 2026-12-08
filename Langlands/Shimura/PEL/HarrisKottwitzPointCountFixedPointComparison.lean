import Langlands.Shimura.PEL.HarrisKottwitzPlaceFixedPointRefinement
import Langlands.Shimura.PEL.HarrisKottwitzPointCount

/-! # The place-model form of the point-count fixed-point sum -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable (v : FinitePlacesAbove F (rationalPrimePlace p))
variable {X Y : Over (Spec (.of (CMIntegralTraitRing v.1)))}

/-- The two closed-fibre maps agree by their projections to the model
and to the residue field. -/
theorem closedLevelMap_eq_placeClosedFibreMap (a : Y ⟶ X) :
    closedLevelMap v a = placeClosedFibreMap v.1 X.hom Y.hom a.left (Over.w a) := by
  apply pullback.hom_ext
  · exact (closedLevelMap_fst v a).trans
      (placeClosedFibreMap_fst v.1 X.hom Y.hom a.left (Over.w a)).symm
  · exact (closedLevelMap_snd v a).trans
      (placeClosedFibreMap_structure v.1 X.hom Y.hom a.left (Over.w a)).symm

local notation "iX" => pullback.fst X.hom (cmIntegralTraitClosedMap v.1)
local notation "iY" => pullback.fst Y.hom (cmIntegralTraitClosedMap v.1)
local notation "prX" => placeGeometricSpecialToClosedFibre v.1 X.hom
local notation "prY" => placeGeometricSpecialToClosedFibre v.1 Y.hom

/-- A closed leg compatible with the trait and the geometric special fibre. -/
abbrev TraitClosedLeg (c : Y ⟶ X) :=
  {c₀ : placeClosedFibre v.1 Y.hom ⟶ placeClosedFibre v.1 X.hom //
    c₀ ≫ iX = iY ≫ c.left ∧ geometricLevelMap v c ≫ prX = prY ≫ c₀}

variable {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]
variable {L : ℕᵒᵖ ⥤ ModuleSheaf X.left R} {a b : Y ⟶ X}

/-- The trait fixed-point sum expressed using closed legs and their two
commuting squares to restrict the coefficient map. -/
def traitFixedPointSumFromClosedLegs
    (u : L ⋙ inverseImage b.left R ⟶ L ⋙ inverseImage a.left R) (j : ℕ)
    (a₀ : TraitClosedLeg v a) (b₀ : TraitClosedLeg v b) : K :=
  let L₀ := L ⋙ inverseImage iX R
  let φ := (L₀.associator (inverseImage prX R)
    (inverseImage (placeGeometricSpecialFrobenius v.1 X.hom j) R)).hom
  fixedPointSum (𝒪 := R) K (placeGeometricSpecialToResidueClosure v.1 X.hom)
    (φ ≫ L₀.whiskerLeft (frobeniusCoefficient (placeClosedFibreStructure v.1 X.hom) prX
      (placeGeometricSpecialFrobenius v.1 X.hom j) j
      (placeGeometricSpecialFrobenius_closed v.1 X.hom j)))
    (correspondenceCoefficient a₀.2.2 b₀.2.2
      (correspondenceCoefficient a₀.2.1 b₀.2.1 u))

/-- The point-count sum for trait-level maps is the place-model sum for their
underlying morphisms with the same coefficient map. -/
theorem traitFixedPointSum_eq_placeModelFixedPointSum (a b : Y ⟶ X)
    (u : L ⋙ inverseImage b.left R ⟶ L ⋙ inverseImage a.left R) (j : ℕ) :
    traitFixedPointSum v a b (𝒪 := R) K u j =
      placeModelFixedPointSum v.1 X.hom Y.hom a.left b.left (Over.w a) (Over.w b) K u j := by
  let closed (c : Y ⟶ X) : TraitClosedLeg v c :=
    ⟨closedLevelMap v c, closedLevelMap_fst v c, geometricLevelMap_closed v c⟩
  let place (c : Y ⟶ X) : TraitClosedLeg v c :=
    ⟨placeClosedFibreMap v.1 X.hom Y.hom c.left (Over.w c),
      placeClosedFibreMap_fst v.1 X.hom Y.hom c.left (Over.w c),
      placeGeometricSpecialFibreMap_closed v.1 X.hom Y.hom c.left (Over.w c)⟩
  change traitFixedPointSumFromClosedLegs v K u j (closed a) (closed b) =
    traitFixedPointSumFromClosedLegs v K u j (place a) (place b)
  exact congrArg₂ (traitFixedPointSumFromClosedLegs v K u j)
    (Subtype.ext (closedLevelMap_eq_placeClosedFibreMap v a))
    (Subtype.ext (closedLevelMap_eq_placeClosedFibreMap v b))

end Langlands.Shimura.PEL.KottwitzPointCount

namespace Langlands.Shimura.PEL.HarrisKottwitz

universe u

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)
variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
variable {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of (v.valuationSubringAtPrime F)))
variable (fY : Y ⟶ Spec (.of (v.valuationSubringAtPrime F)))
variable (a b : Y ⟶ X) (ha : a ≫ fX = fY) (hb : b ≫ fX = fY)
variable {L : ℕᵒᵖ ⥤ ModuleSheaf X R}

/-- Scalar multiplication of the coefficient map multiplies the place-model sum,
including after both restrictions. -/
theorem placeModelFixedPointSum_nsmul
    (u : L ⋙ inverseImage b R ⟶ L ⋙ inverseImage a R) (j d : ℕ)
    [Finite (fixedPoints (placeGeometricSpecialToResidueClosure v fX)
      (placeGeometricSpecialFibreMap v fX fY a ha) (placeGeometricSpecialFibreMap v fX fY b hb)
      (placeGeometricSpecialFrobenius v fX j))] :
    placeModelFixedPointSum v fX fY a b ha hb K (d • u) j =
      d • placeModelFixedPointSum v fX fY a b ha hb K u j := by
  simp only [placeModelFixedPointSum, correspondenceCoefficient_nsmul, fixedPointSum_nsmul]

end Langlands.Shimura.PEL.HarrisKottwitz
