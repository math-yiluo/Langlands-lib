import Langlands.Shimura.PEL.HarrisKottwitzClosedFibreMaps
import Langlands.Shimura.PEL.HarrisKottwitzConjugatePlaceTrait
import Langlands.Shimura.PEL.HarrisKottwitzLefschetzResidueFields
import WeilConjectures.AlgebraicGeometry.Morphisms.Frobenius

/-! # Geometric special fibres at conjugate places -/

noncomputable section

namespace Langlands.Shimura.PEL.KottwitzPointCount

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open IsDedekindDomain IsLocalRing NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.KottwitzUnramified

set_option autoImplicit false
set_option hygiene false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E F : Type} [Field E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove F (rationalPrimePlace p))

local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
local notation "kᵥ" => ResidueField (CMIntegralTraitRing v.1)
local notation "k𝑤" => ResidueField (CMIntegralTraitRing (w).1)
local notation "Ωᵥ" => LocalResidueClosure v.1
local notation "Ω𝑤" => LocalResidueClosure (w).1
local notation "ε" => ResidueField.mapEquiv (cmConjugatePlaceTraitRingEquiv E v)
local notation "rᵥ" => Spec.map (CommRingCat.ofHom (localGeometricResidueMap v.1))
local notation "r𝑤" => Spec.map (CommRingCat.ofHom (localGeometricResidueMap (w).1))

variable (E) in
/-- Extend the residue field comparison to the chosen algebraic closures. -/
def cmConjugatePlaceResidueClosureEquiv : Ωᵥ ≃+* Ω𝑤 := by
  letI : Algebra kᵥ Ωᵥ := placeClosedResidueAlgebra v.1
  letI : Algebra k𝑤 Ω𝑤 := placeClosedResidueAlgebra (w).1
  letI : IsAlgClosure kᵥ Ωᵥ := placeClosedResidue_isAlgClosure v.1
  letI : IsAlgClosure k𝑤 Ω𝑤 := placeClosedResidue_isAlgClosure (w).1
  exact IsAlgClosure.equivOfEquiv Ωᵥ Ω𝑤 ε

variable (E) in
/-- Comparison of the spectra of the two geometric residue fields. -/
def cmConjugatePlaceResidueClosureIso : Spec (.of Ω𝑤) ≅ Spec (.of Ωᵥ) :=
  Scheme.Spec.mapIso (cmConjugatePlaceResidueClosureEquiv E v).toCommRingCatIso.op

local notation "eΩ" => cmConjugatePlaceResidueClosureIso E v
local notation "e₀" => cmConjugatePlaceResidueIso E v

@[reassoc]
theorem cmConjugatePlaceResidueClosureIso_hom_residue :
    (eΩ).hom ≫ rᵥ = r𝑤 ≫ (e₀).hom := by
  change Spec.map (CommRingCat.ofHom (cmConjugatePlaceResidueClosureEquiv E v).toRingHom) ≫ rᵥ =
    r𝑤 ≫ Spec.map (CommRingCat.ofHom (ε).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun f => Spec.map (CommRingCat.ofHom f))
  let : Algebra kᵥ Ωᵥ := placeClosedResidueAlgebra v.1
  let : Algebra k𝑤 Ω𝑤 := placeClosedResidueAlgebra (w).1
  let : IsAlgClosure kᵥ Ωᵥ := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosure k𝑤 Ω𝑤 := placeClosedResidue_isAlgClosure (w).1
  exact IsAlgClosure.equivOfEquiv_comp_algebraMap Ωᵥ Ω𝑤 ε

local notation "B" => PrimeLocalRingOfIntegers F p
local notation "conj" => cmConjugateTraitBaseChange (E := E) p (w).1
local notation "direct" => Over.pullback (traitToPrimeLocal v)
local notation "s𝑤" S:arg => placeGeometricSpecialToResidueClosure (w).1 ((conj).obj S).hom
local notation "sᵥ" S:arg => placeGeometricSpecialToResidueClosure v.1 ((direct).obj S).hom
local notation "p𝑤" S:arg => placeGeometricSpecialToClosedFibre (w).1 ((conj).obj S).hom
local notation "pᵥ" S:arg => placeGeometricSpecialToClosedFibre v.1 ((direct).obj S).hom
local notation "f𝑤" S:arg => placeClosedFibreStructure (w).1 ((conj).obj S).hom
local notation "fᵥ" S:arg => placeClosedFibreStructure v.1 ((direct).obj S).hom
local notation "i₀" S:arg => cmConjugatePlaceClosedModelIso E v S
local notation "pb𝑤" S:arg => placeGeometricSpecial_isPullback (w).1 ((conj).obj S).hom
local notation "pbᵥ" S:arg => placeGeometricSpecial_isPullback v.1 ((direct).obj S).hom

variable (E) in
/-- The place-model comparison after base change to the geometric residue fields. -/
def cmConjugatePlaceGeometricModelIso (S : Over (Spec (.of B))) :
    placeGeometricSpecialFibre (w).1 ((conj).obj S).hom ≅
      placeGeometricSpecialFibre v.1 ((direct).obj S).hom :=
  (pb𝑤 S).isoPullback ≪≫
    asIso (pullback.map (f𝑤 S) r𝑤 (fᵥ S) rᵥ (i₀ S).hom (eΩ).hom (e₀).hom
      (cmConjugatePlaceClosedModelIso_hom_snd (E := E) v S).symm
      (cmConjugatePlaceResidueClosureIso_hom_residue (E := E) v).symm) ≪≫
    (pbᵥ S).isoPullback.symm

local notation "i" S:arg => cmConjugatePlaceGeometricModelIso E v S

@[reassoc]
theorem cmConjugatePlaceGeometricModelIso_hom_closed (S : Over (Spec (.of B))) :
    (i S).hom ≫ pᵥ S = p𝑤 S ≫ (i₀ S).hom := by
  simp only [cmConjugatePlaceGeometricModelIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    IsPullback.isoPullback_inv_fst, asIso_hom, pullback.map, pullback.lift_fst,
    IsPullback.isoPullback_hom_fst_assoc]

@[reassoc]
theorem cmConjugatePlaceGeometricModelIso_hom_residue (S : Over (Spec (.of B))) :
    (i S).hom ≫ sᵥ S = s𝑤 S ≫ (eΩ).hom := by
  simp only [cmConjugatePlaceGeometricModelIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    IsPullback.isoPullback_inv_snd, asIso_hom, pullback.map, pullback.lift_snd,
    IsPullback.isoPullback_hom_snd_assoc]

/-- The geometric comparison commutes with the maps induced by the original models. -/
@[reassoc]
theorem cmConjugatePlaceGeometricModelIso_hom_naturality
    {S T : Over (Spec (.of B))} (f : S ⟶ T) :
    geometricLevelMap (w) ((conj).map f) ≫ (i T).hom =
      (i S).hom ≫ geometricLevelMap v ((direct).map f) := by
  apply (pbᵥ T).hom_ext
  · simp only [Category.assoc, cmConjugatePlaceGeometricModelIso_hom_closed,
      geometricLevelMap_closed, reassoc_of% geometricLevelMap_closed,
      cmConjugatePlaceGeometricModelIso_hom_closed_assoc,
      cmConjugatePlaceClosedModelIso_hom_naturality]
  · simp only [Category.assoc, cmConjugatePlaceGeometricModelIso_hom_residue,
      geometricLevelMap, placeGeometricSpecialToResidueClosure, placeGeometricSpecialFibreMap_snd,
      placeGeometricSpecialFibreMap_snd_assoc]

private theorem closedModelFrobenius_comm (S : Over (Spec (.of B))) :
    (f𝑤 S).modelFrobenius ≫ (i₀ S).hom = (i₀ S).hom ≫ (fᵥ S).modelFrobenius := by
  have hcard : Nat.card kᵥ = Nat.card k𝑤 := Nat.card_congr (ε).toEquiv
  have hv : (fᵥ S).modelFrobenius.IsFrobenius (Nat.card k𝑤) :=
    hcard ▸ (fᵥ S).isFrobenius_modelFrobenius
  exact ((f𝑤 S).isFrobenius_modelFrobenius.comp_eq_comp (f𝑤 S) hv (i₀ S).hom).symm

private theorem closedModelFrobeniusPower_comm (S : Over (Spec (.of B))) (j : ℕ) :
    End.asHom (End.of (f𝑤 S).modelFrobenius ^ j) ≫ (i₀ S).hom =
      (i₀ S).hom ≫ End.asHom (End.of (fᵥ S).modelFrobenius ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [pow_succ, End.mul_asHom, Category.assoc]
    rw [ih, ← Category.assoc (f𝑤 S).modelFrobenius,
      closedModelFrobenius_comm (E := E) v S, Category.assoc]

/-- The geometric comparison intertwines the base-changed residue Frobenius powers. -/
@[reassoc]
theorem cmConjugatePlaceGeometricModelIso_hom_frobenius (S : Over (Spec (.of B))) (j : ℕ) :
    placeGeometricSpecialFrobenius (w).1 ((conj).obj S).hom j ≫ (i S).hom =
      (i S).hom ≫ placeGeometricSpecialFrobenius v.1 ((direct).obj S).hom j := by
  apply (pbᵥ S).hom_ext
  · simp only [Category.assoc, cmConjugatePlaceGeometricModelIso_hom_closed,
      cmConjugatePlaceGeometricModelIso_hom_closed_assoc, placeGeometricSpecialFrobenius_closed,
      placeGeometricSpecialFrobenius_closed_assoc,
      closedModelFrobeniusPower_comm (E := E) v S j]
  · simp only [Category.assoc, cmConjugatePlaceGeometricModelIso_hom_residue,
      placeGeometricSpecialFrobenius_residue, placeGeometricSpecialFrobenius_residue_assoc]

end Langlands.Shimura.PEL.KottwitzPointCount
