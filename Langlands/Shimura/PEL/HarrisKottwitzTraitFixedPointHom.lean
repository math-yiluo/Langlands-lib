import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
import Langlands.Shimura.PEL.HarrisKottwitzPointCountGeometry

/-! # The represented morphisms underlying trait fixed points -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open IsDedekindDomain IsLocalRing
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open NumberField

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove F (rationalPrimePlace p))

local notation "O" => CMIntegralTraitRing v.1
local notation "k" => ResidueField O
local notation "κ" => LocalResidueClosure v.1
local notation "A" => Langlands.Cohomology.EtaleSmoothProperInertia.localClosureIntegers v.1
local notation "Tκ" => Spec (.of κ)
local notation "tA" => Spec.map (CommRingCat.ofHom (valuationSubringToLocalClosureIntegers v.1))
local notation "ts" => Spec.map (CommRingCat.ofHom (residue A))

/-- The geometric residue point of the trait, viewed over the prime-local PEL base. -/
def traitGeometricBase : PrimeLocalBases F p :=
  ⟨Over.mk ((ts ≫ tA) ≫ traitToPrimeLocal v), inferInstanceAs (IsLocallyNoetherian Tκ)⟩

instance traitGeometricBase_connected : ConnectedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (ConnectedSpace Tκ)

/-- The arithmetic Frobenius power of the geometric residue field. -/
def traitResidueFrobenius (j : ℕ) : κ ≃+* κ :=
  (localResidueAction v.1 ((geometricFrobeniusLift v.1 ^ j)⁻¹)).toRingEquiv

theorem traitResidueFrobenius_apply (j : ℕ) (x : κ) :
    traitResidueFrobenius v j x = x ^ (residueCardinality v.1 ^ j) :=
  localResidueAction_geometricFrobeniusLift_pow_inv_apply v.1 j x

private theorem traitResidueFrobenius_over (j : ℕ) :
    Spec.map (CommRingCat.ofHom (traitResidueFrobenius v j).toRingHom) ≫ (ts ≫ tA) =
      ts ≫ tA := by
  rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
    (((traitResidueFrobenius v j).toRingHom.comp (residue A)).comp
      (valuationSubringToLocalClosureIntegers v.1))) = _
  change Spec.map (CommRingCat.ofHom
    (((localResidueAction v.1 ((geometricFrobeniusLift v.1 ^ j)⁻¹)).toRingHom.comp
      (residue A)).comp (valuationSubringToLocalClosureIntegers v.1))) = _
  rw [localClosureIntegerAut_comp_residue, RingHom.comp_assoc,
    localClosureIntegerAut_comp_base]
  rfl

/-- The spectrum map of arithmetic Frobenius on the geometric residue field, over
the prime-local base. -/
def traitGeometricFrobenius (j : ℕ) : traitGeometricBase v ⟶ traitGeometricBase v :=
  ObjectProperty.homMk (Over.homMk
    (Spec.map (CommRingCat.ofHom (traitResidueFrobenius v j).toRingHom)) (by
      change Spec.map (CommRingCat.ofHom (traitResidueFrobenius v j).toRingHom) ≫
        (ts ≫ tA) ≫ traitToPrimeLocal v = (ts ≫ tA) ≫ traitToPrimeLocal v
      rw [← Category.assoc, traitResidueFrobenius_over]))

private theorem residueClosure_char : (ringChar k : κ) = 0 := by
  rw [← map_natCast (localGeometricResidueMap v.1), ringChar.Nat.cast_ringChar, map_zero]

private theorem traitGeometricFrobenius_eq_iterate (j : ℕ) :
    (traitGeometricFrobenius v j).hom.left =
      (Tκ).iterateFrobenius (FiniteField.ringChar_prime k)
        (Scheme.isOfCharacteristic_Spec (residueClosure_char v))
        (FiniteField.frobeniusExponent k * j) := by
  have hk := residueClosure_char v
  rw [Scheme.iterateFrobenius_Spec _ _ hk]
  have hr : iterateFrobeniusOfPrime (CommRingCat.of κ) (FiniteField.ringChar_prime k) hk
      (FiniteField.frobeniusExponent k * j) = (traitResidueFrobenius v j).toRingHom := by
    apply RingHom.ext
    intro x
    rw [iterateFrobeniusOfPrime_apply]
    change x ^ (ringChar k ^ (FiniteField.frobeniusExponent k * j)) = traitResidueFrobenius v j x
    rw [traitResidueFrobenius_apply, pow_mul,
      ← FiniteField.card_eq_ringChar_pow_frobeniusExponent, placeResidueField_card]
  rw [hr]
  rfl

variable (X : PrimeLocalBases F p)

local notation "f" X:max => (traitModel v X).hom
local notation "Xs" X:max => placeGeometricSpecialFibre v.1 (f X)
local notation "q" X:max => placeGeometricSpecialToResidueClosure v.1 (f X)
local notation "π" X:max => placeGeometricSpecialProjection v.1 (f X)

/-- The projection of the geometric special fibre to the prime-local level scheme. -/
abbrev traitGeometricProjection : Xs X ⟶ X.obj.left :=
  π X ≫ pullback.fst X.obj.hom (traitToPrimeLocal v)

private theorem traitGeometric_isPullback :
    IsPullback (traitGeometricProjection v X) (q X) X.obj.hom (traitGeometricBase v).obj.hom :=
  ((IsPullback.of_hasPullback (pullback.snd (f X) tA) ts).paste_horiz
    (IsPullback.of_hasPullback (f X) tA)).paste_horiz
    (IsPullback.of_hasPullback X.obj.hom (traitToPrimeLocal v))

private def traitPointHomEquiv :
    {y : Tκ ⟶ Xs X // y ≫ q X = 𝟙 _} ≃ (traitGeometricBase v ⟶ X) where
  toFun y := ObjectProperty.homMk (Over.homMk (y.1 ≫ traitGeometricProjection v X) (by
    rw [Category.assoc, (traitGeometric_isPullback v X).w, ← Category.assoc, y.2]
    exact Category.id_comp (traitGeometricBase v).obj.hom))
  invFun y := ⟨(traitGeometric_isPullback v X).lift y.hom.left (𝟙 _)
    ((Over.w y.hom).trans (Category.id_comp _).symm), by simp⟩
  left_inv y := by
    apply Subtype.ext
    apply (traitGeometric_isPullback v X).hom_ext
    · exact (traitGeometric_isPullback v X).lift_fst _ _ _
    · rw [(traitGeometric_isPullback v X).lift_snd, y.2]
  right_inv y := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact (traitGeometric_isPullback v X).lift_fst _ _ _

private theorem point_comp_frobenius_projection (j : ℕ) (y : Tκ ⟶ Xs X) :
    y ≫ placeGeometricSpecialFrobenius v.1 (f X) j ≫ traitGeometricProjection v X =
      (traitGeometricFrobenius v j).hom.left ≫ y ≫ traitGeometricProjection v X := by
  let g := geometricFrobeniusLift v.1 ^ j
  have hκ := residueClosure_char v
  have hnat := Scheme.comp_iterateFrobenius (FiniteField.ringChar_prime k)
    (y ≫ placeGeometricSpecialMap v.1 (f X) g) (placeGeometricSpecial_char v.1 (f X))
    (Scheme.isOfCharacteristic_Spec hκ) (FiniteField.frobeniusExponent k * j)
  change (y ≫ placeGeometricSpecialMap v.1 (f X) g) ≫
      placeGeometricSpecialAbsoluteFrobenius v.1 (f X) j =
    (Tκ).iterateFrobenius (FiniteField.ringChar_prime k) (Scheme.isOfCharacteristic_Spec hκ)
      (FiniteField.frobeniusExponent k * j) ≫
        (y ≫ placeGeometricSpecialMap v.1 (f X) g) at hnat
  rw [← traitGeometricFrobenius_eq_iterate] at hnat
  rw [← placeGeometricSpecialMap_comp_absoluteFrobenius, ← Category.assoc y, ← Category.assoc y,
    hnat]
  simp only [traitGeometricProjection, Category.assoc, placeGeometricSpecialMap_over_assoc]

variable {X} {Y : PrimeLocalBases F p} (a : Y ⟶ X)

local notation "geo" a:max => geometricLevelMap v (traitLevelMap v a)

private theorem geometricLevel_to_residue : geo a ≫ q X = q Y :=
  placeGeometricSpecialFibreMap_snd v.1 _ _ _ _

@[reassoc]
private theorem geometricLevel_to_scheme :
    geo a ≫ traitGeometricProjection v X = traitGeometricProjection v Y ≫ a.hom.left := by
  have ht : (traitLevelMap v a).left ≫ pullback.fst X.obj.hom (traitToPrimeLocal v) =
      pullback.fst Y.obj.hom (traitToPrimeLocal v) ≫ a.hom.left :=
    pullback.lift_fst _ _ _
  rw [traitGeometricProjection, ← Category.assoc, geometricLevelMap,
    placeGeometricSpecialFibreMap_over, Category.assoc, ht, ← Category.assoc]

private theorem point_comp_geometricLevel (y : Tκ ⟶ Xs Y) :
    (y ≫ geo a) ≫ traitGeometricProjection v X =
      (y ≫ traitGeometricProjection v Y) ≫ a.hom.left := by
  calc
    _ = y ≫ (geo a ≫ traitGeometricProjection v X) := Category.assoc _ _ _
    _ = y ≫ (traitGeometricProjection v Y ≫ a.hom.left) :=
      congrArg (fun z => y ≫ z) (geometricLevel_to_scheme v a)
    _ = _ := (Category.assoc _ _ _).symm

variable (b : Y ⟶ X) (j : ℕ)

private theorem pointHom_fixed_iff (y : {y : Tκ ⟶ Xs Y // y ≫ q Y = 𝟙 _}) :
    y.1 ≫ geo a = (y.1 ≫ geo b) ≫ placeGeometricSpecialFrobenius v.1 (f X) j ↔
      traitPointHomEquiv v Y y ≫ a =
        traitGeometricFrobenius v j ≫ traitPointHomEquiv v Y y ≫ b := by
  have ha : (y.1 ≫ geo a) ≫ traitGeometricProjection v X =
      (traitPointHomEquiv v Y y ≫ a).hom.left :=
    point_comp_geometricLevel v a y.1
  have hb : ((y.1 ≫ geo b) ≫ placeGeometricSpecialFrobenius v.1 (f X) j) ≫
      traitGeometricProjection v X =
        (traitGeometricFrobenius v j ≫ traitPointHomEquiv v Y y ≫ b).hom.left := by
    change ((y.1 ≫ geo b) ≫ placeGeometricSpecialFrobenius v.1 (f X) j) ≫
        traitGeometricProjection v X =
      (traitGeometricFrobenius v j).hom.left ≫ (y.1 ≫ traitGeometricProjection v Y) ≫ b.hom.left
    rw [Category.assoc (y.1 ≫ geo b), point_comp_frobenius_projection,
      point_comp_geometricLevel]
  constructor
  · intro h
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    rw [← ha, ← hb, h]
  · intro h
    apply (traitGeometric_isPullback v X).hom_ext
    · rw [ha, hb, h]
    · simp only [Category.assoc, geometricLevel_to_residue,
        placeGeometricSpecialFrobenius_residue]

/-- Geometric fixed points of the trait correspondence are precisely the
prime-local points whose first image agrees with Frobenius precomposition of
their second image. -/
def traitFixedPointHomEquiv :
    fixedPoints (q X) (geo a) (geo b) (placeGeometricSpecialFrobenius v.1 (f X) j) ≃
      {y : traitGeometricBase v ⟶ Y // y ≫ a = traitGeometricFrobenius v j ≫ y ≫ b} where
  toFun y :=
    let z : {z : Tκ ⟶ Xs Y // z ≫ q Y = 𝟙 _} := ⟨y.1, by
      simpa only [geometricLevel_to_residue v a] using y.2.1⟩
    ⟨traitPointHomEquiv v Y z, (pointHom_fixed_iff v a b j z).mp y.2.2⟩
  invFun y :=
    let z := (traitPointHomEquiv v Y).symm y.1
    ⟨z.1, by simp only [geometricLevel_to_residue v a, z.2],
      (pointHom_fixed_iff v a b j z).mpr (by
        simpa only [z, Equiv.apply_symm_apply] using y.2)⟩
  left_inv y := by
    apply Subtype.ext
    let z : {z : Tκ ⟶ Xs Y // z ≫ q Y = 𝟙 _} := ⟨y.1, by
      simpa only [geometricLevel_to_residue v a] using y.2.1⟩
    change ((traitPointHomEquiv v Y).symm ((traitPointHomEquiv v Y) z)).1 = z.1
    exact congrArg Subtype.val ((traitPointHomEquiv v Y).symm_apply_apply z)
  right_inv y := by
    apply Subtype.ext
    exact (traitPointHomEquiv v Y).apply_symm_apply y.1

/-- The over-base morphism underlying a fixed point is its composite with the
projection from the geometric special fibre. -/
theorem traitFixedPointHomEquiv_apply_hom_left
    (y : fixedPoints (q X) (geo a) (geo b) (placeGeometricSpecialFrobenius v.1 (f X) j)) :
    ((traitFixedPointHomEquiv v a b j y).1).hom.left = y.1 ≫ traitGeometricProjection v Y := rfl

end Langlands.Shimura.PEL.KottwitzPointCount
