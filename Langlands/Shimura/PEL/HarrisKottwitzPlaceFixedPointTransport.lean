import Langlands.Geometry.EtaleCorrespondenceCoefficientTransport
import Langlands.Geometry.EtaleModelCorrespondenceBaseChange
import Langlands.Shimura.PEL.HarrisKottwitzPlaceFixedPointRefinement

/-! # Transport of place-model fixed-point sums -/

noncomputable section

universe u

namespace Langlands.Shimura.PEL.HarrisKottwitz

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open NumberField IsLocalRing
open Langlands.GaloisRepresentation
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

set_option autoImplicit false
set_option quotPrecheck false

/-- Transporting a trait correspondence coefficient along an isomorphism of
its coefficient systems preserves the sum of local Frobenius traces. -/
theorem placeModelFixedPointSum_transportCorrespondenceCoefficient
    {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)
    {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
    {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of (v.valuationSubringAtPrime F)))
    (fY : Y ⟶ Spec (.of (v.valuationSubringAtPrime F)))
    (a b : Y ⟶ X) (ha : a ≫ fX = fY) (hb : b ≫ fX = fY)
    {L M : ℕᵒᵖ ⥤ ModuleSheaf X R} (e : L ≅ M)
    (c : L ⋙ inverseImage b R ⟶ L ⋙ inverseImage a R) (j : ℕ) :
    placeModelFixedPointSum v fX fY a b ha hb K (transportCorrespondenceCoefficient e c) j =
      placeModelFixedPointSum v fX fY a b ha hb K c j := by
  let p₀ := pullback.fst fX (Spec.map (CommRingCat.ofHom (residue (v.valuationSubringAtPrime F))))
  let ha₀ := placeClosedFibreMap_fst v fX fY a ha
  let hb₀ := placeClosedFibreMap_fst v fX fY b hb
  exact (fixedPointSum_eq_of_modelCoefficientIso (K := K)
    (placeGeometricSpecialToResidueClosure v fX) (placeClosedFibreStructure v fX) j
    (placeGeometricSpecialFrobenius_closed v fX j)
    (placeGeometricSpecialFibreMap_closed v fX fY a ha)
    (placeGeometricSpecialFibreMap_closed v fX fY b hb)
    (Functor.isoWhiskerRight e (inverseImage p₀ R))
    (correspondenceCoefficient ha₀ hb₀ c)
    (correspondenceCoefficient ha₀ hb₀ (transportCorrespondenceCoefficient e c))
    (correspondenceCoefficient_intertwine ha₀ hb₀ e.hom c
      (transportCorrespondenceCoefficient e c) (transportCorrespondenceCoefficient_comp e c))).symm

end Langlands.Shimura.PEL.HarrisKottwitz
