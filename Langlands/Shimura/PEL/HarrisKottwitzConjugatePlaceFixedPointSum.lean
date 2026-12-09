import Langlands.Geometry.EtaleModelCorrespondenceBaseChange
import Langlands.Shimura.PEL.HarrisKottwitzConjugatePlaceGeometricFibre
import Langlands.Shimura.PEL.HarrisKottwitzPointCount

/-! # The trait fixed-point sum at conjugate places -/

noncomputable section

namespace Langlands.Shimura.PEL.KottwitzPointCount

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open IsLocalRing NumberField
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.KottwitzUnramified

set_option autoImplicit false
set_option hygiene false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {E F : Type} [Field E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove F (rationalPrimePlace p))
variable {R : Type} [CommRing R]

local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
local notation "direct" => Over.pullback (traitToPrimeLocal v)
local notation "conj" => cmConjugateTraitBaseChange (E := E) p (w).1
local notation "B" => PrimeLocalRingOfIntegers F p
local notation "i" S:arg => ((cmConjugatePlaceModelIso E v).app S).hom
local notation "i₀" S:arg => (cmConjugatePlaceClosedModelIso E v S).hom
local notation "jᵥ" S:arg => pullback.fst ((direct).obj S).hom (cmIntegralTraitClosedMap v.1)
local notation "j𝑤" S:arg => pullback.fst ((conj).obj S).hom (cmIntegralTraitClosedMap (w).1)
local notation "kᵥ" => ResidueField (CMIntegralTraitRing v.1)
local notation "k𝑤" => ResidueField (CMIntegralTraitRing (w).1)
local notation "I[" f "]" => inverseImage f R

variable {S C : Over (Spec (.of B))} {L : ℕᵒᵖ ⥤ ModuleSheaf ((direct).obj S).left R}

private theorem conjugatePlaceTraitLeg (a : C ⟶ S) :
    ((conj).map a).left ≫ i S = i C ≫ ((direct).map a).left :=
  (cmConjugatePlaceModelIso E v).hom.naturality a

variable (E) in
/-- The coefficient map transported to the base changes on the conjugate trait. -/
def cmConjugatePlaceTraitCoefficient (a b : C ⟶ S)
    (u : L ⋙ I[((direct).map b).left] ⟶ L ⋙ I[((direct).map a).left]) :
    (L ⋙ I[i S]) ⋙ I[((conj).map b).left] ⟶ (L ⋙ I[i S]) ⋙ I[((conj).map a).left] :=
  correspondenceCoefficient (conjugatePlaceTraitLeg (E := E) v a)
    (conjugatePlaceTraitLeg (E := E) v b) u

/-- The trait fixed-point sum agrees with the sum for the transported coefficient
on the conjugate trait, at the same Frobenius power. -/
theorem traitFixedPointSum_conjugatePlace (K : Type) [Field K] [Algebra R K]
    (a b : C ⟶ S) (u : L ⋙ I[((direct).map b).left] ⟶ L ⋙ I[((direct).map a).left]) (j : ℕ) :
    traitFixedPointSum (w) ((conj).map a) ((conj).map b) K
        (cmConjugatePlaceTraitCoefficient E v a b u) j =
      traitFixedPointSum v ((direct).map a) ((direct).map b) K u j := by
  let ε := ResidueField.mapEquiv (cmConjugatePlaceTraitRingEquiv E v)
  have hchar : ringChar kᵥ = ringChar k𝑤 := by
    rw [ringChar.eq_iff]
    exact (ε.toRingHom.charP_iff ε.injective _).mpr inferInstance
  have hcard : Nat.card kᵥ = Nat.card k𝑤 := Nat.card_congr ε.toEquiv
  let L₀ := L ⋙ I[jᵥ S]
  let M₀ := (L ⋙ I[i S]) ⋙ I[j𝑤 S]
  let ua := closedLevelMap_fst v ((direct).map a)
  let ub := closedLevelMap_fst v ((direct).map b)
  let va := closedLevelMap_fst (w) ((conj).map a)
  let vb := closedLevelMap_fst (w) ((conj).map b)
  let ca := cmConjugatePlaceClosedModelIso_hom_naturality (E := E) v a
  let cb := cmConjugatePlaceClosedModelIso_hom_naturality (E := E) v b
  let ga := geometricLevelMap_closed v ((direct).map a)
  let gb := geometricLevelMap_closed v ((direct).map b)
  let ha := geometricLevelMap_closed (w) ((conj).map a)
  let hb := geometricLevelMap_closed (w) ((conj).map b)
  let u₀ := correspondenceCoefficient ua ub u
  let u₁ := correspondenceCoefficient ca cb u₀
  let u₂ := correspondenceCoefficient va vb (cmConjugatePlaceTraitCoefficient E v a b u)
  let hS := cmConjugatePlaceClosedModelIso_hom_fst (E := E) v S
  let hC := cmConjugatePlaceClosedModelIso_hom_fst (E := E) v C
  let e : L₀ ⋙ I[i₀ S] ≅ M₀ := projectionCoefficientSquareIso L hS
  have hu := correspondenceCoefficient_baseChange_projection hS hC
    (conjugatePlaceTraitLeg (E := E) v a) (conjugatePlaceTraitLeg (E := E) v b)
    ua ub va vb ca cb u
  let s := placeGeometricSpecialToResidueClosure v.1 ((direct).obj S).hom
  let s' := placeGeometricSpecialToResidueClosure (w).1 ((conj).obj S).hom
  let f₀ := placeClosedFibreStructure v.1 ((direct).obj S).hom
  let f₀' := placeClosedFibreStructure (w).1 ((conj).obj S).hom
  let hF := placeGeometricSpecialFrobenius_closed v.1 ((direct).obj S).hom j
  let hF' := placeGeometricSpecialFrobenius_closed (w).1 ((conj).obj S).hom j
  change fixedPointSum K s' (geometricFrobeniusCoefficient f₀' j hF' M₀)
      (correspondenceCoefficient ha hb u₂) =
    fixedPointSum K s (geometricFrobeniusCoefficient f₀ j hF L₀)
      (correspondenceCoefficient ga gb u₀)
  calc
    _ = fixedPointSum K s' (geometricFrobeniusCoefficient f₀' j hF' (L₀ ⋙ I[i₀ S]))
        (correspondenceCoefficient ha hb u₁) :=
      (fixedPointSum_eq_of_modelCoefficientIso s' f₀' j hF' ha hb e u₁ u₂ hu).symm
    _ = _ := fixedPointSum_geometricModel_baseChange K f₀ f₀' hchar hcard
      (cmConjugatePlaceGeometricModelIso E v S) (cmConjugatePlaceGeometricModelIso E v C)
      (cmConjugatePlaceResidueClosureIso E v)
      (cmConjugatePlaceGeometricModelIso_hom_closed (E := E) v S)
      (cmConjugatePlaceGeometricModelIso_hom_closed (E := E) v C)
      ca cb ga gb ha hb
      (cmConjugatePlaceGeometricModelIso_hom_naturality (E := E) v a)
      (cmConjugatePlaceGeometricModelIso_hom_naturality (E := E) v b)
      (cmConjugatePlaceGeometricModelIso_hom_frobenius (E := E) v S j)
      (cmConjugatePlaceGeometricModelIso_hom_residue (E := E) v S).symm j hF hF' u₀

end Langlands.Shimura.PEL.KottwitzPointCount
