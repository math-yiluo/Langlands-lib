import Batteries.Tactic.OpenPrivate
import Langlands.Shimura.PEL.HarrisKottwitzTraitFixedPointHom
import Langlands.Shimura.PEL.HarrisKottwitzTraitLocalOperator

/-! # Prime-local points on the Harris trait model -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing NumberField
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open private traitResidueFrobenius_over geometricLevel_to_residue
  from Langlands.Shimura.PEL.HarrisKottwitzTraitFixedPointHom

variable {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove F (rationalPrimePlace p))
  {X Y : PrimeLocalBases F p}

local notation "κ" => LocalResidueClosure v.1
local notation "Z" => Spec (.of κ)
local notation "tA" => Spec.map (CommRingCat.ofHom (valuationSubringToLocalClosureIntegers v.1))
local notation "A" => Langlands.Cohomology.EtaleSmoothProperInertia.localClosureIntegers v.1
local notation "ts" => Spec.map (CommRingCat.ofHom (residue A))

/-- The point on the base-changed level scheme that lies over the geometric
residue point of the trait and projects to the given prime-local point. -/
def traitModelPoint (x : traitGeometricBase v ⟶ X) : Z ⟶ (traitModel v X).left :=
  pullback.lift x.hom.left (ts ≫ tA) (Over.w x.hom)

@[reassoc]
theorem traitModelPoint_fst (x : traitGeometricBase v ⟶ X) :
    traitModelPoint v x ≫ pullback.fst X.obj.hom (traitToPrimeLocal v) = x.hom.left :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem traitModelPoint_over (x : traitGeometricBase v ⟶ X) :
    traitModelPoint v x ≫ (traitModel v X).hom = ts ≫ tA :=
  pullback.lift_snd _ _ _

theorem traitModelPoint_comp (x : traitGeometricBase v ⟶ X) (a : X ⟶ Y) :
    traitModelPoint v x ≫ (traitLevelMap v a).left = traitModelPoint v (x ≫ a) := by
  apply pullback.hom_ext
  · have h : (traitLevelMap v a).left ≫ pullback.fst Y.obj.hom (traitToPrimeLocal v) =
        pullback.fst X.obj.hom (traitToPrimeLocal v) ≫ a.hom.left :=
      pullback.lift_fst _ _ _
    rw [Category.assoc, h, traitModelPoint_fst_assoc, traitModelPoint_fst]
    rfl
  · change (traitModelPoint v x ≫ (traitLevelMap v a).left) ≫ (traitModel v Y).hom =
      traitModelPoint v (x ≫ a) ≫ (traitModel v Y).hom
    rw [Category.assoc, Over.w (traitLevelMap v a), traitModelPoint_over, traitModelPoint_over]

theorem traitModelPoint_frobenius (m : ℕ) (x : traitGeometricBase v ⟶ X) :
    (traitGeometricFrobenius v m).hom.left ≫ traitModelPoint v x =
      traitModelPoint v (traitGeometricFrobenius v m ≫ x) := by
  apply pullback.hom_ext
  · rw [Category.assoc, traitModelPoint_fst, traitModelPoint_fst]
    rfl
  · change ((traitGeometricFrobenius v m).hom.left ≫ traitModelPoint v x) ≫ (traitModel v X).hom =
      traitModelPoint v (traitGeometricFrobenius v m ≫ x) ≫ (traitModel v X).hom
    rw [Category.assoc, traitModelPoint_over, traitModelPoint_over]
    exact traitResidueFrobenius_over v m

theorem traitGeometricFrobenius_residueSpectrum (m : ℕ) :
    localResidueSpectrumMap v.1 (geometricFrobeniusLift v.1 ^ m) ≫
      (traitGeometricFrobenius v m).hom.left = 𝟙 Z := by
  let g := geometricFrobeniusLift v.1 ^ m
  change Spec.map (CommRingCat.ofHom (localResidueAction v.1 g).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (localResidueAction v.1 g⁻¹).toRingHom) = _
  rw [← Spec.map_comp]
  have h : (localResidueAction v.1 g).toRingHom.comp
      (localResidueAction v.1 g⁻¹).toRingHom = RingHom.id κ := by
    ext x
    change localResidueAction v.1 g (localResidueAction v.1 g⁻¹ x) = x
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  change Spec.map (CommRingCat.ofHom ((localResidueAction v.1 g).toRingHom.comp
    (localResidueAction v.1 g⁻¹).toRingHom)) = _
  rw [h]
  exact Spec.map_id _

theorem traitModelPoint_fixedPointHomEquiv (a b : X ⟶ Y) (m : ℕ)
    (z : traitCorrespondenceFixedPoints v (traitLevelMap v a) (traitLevelMap v b) m) :
    traitModelPoint v (traitFixedPointHomEquiv v a b m z).1 =
      traitCorrespondencePoint v z.1 := by
  apply pullback.hom_ext
  · rw [traitModelPoint_fst, traitFixedPointHomEquiv_apply_hom_left,
      traitCorrespondencePoint_eq_projection]
    exact (Category.assoc _ _ _).symm
  · change traitModelPoint v (traitFixedPointHomEquiv v a b m z).1 ≫ (traitModel v X).hom =
      traitCorrespondencePoint v z.1 ≫ (traitModel v X).hom
    have hz : z.1 ≫ placeGeometricSpecialToResidueClosure v.1 (traitModel v X).hom = 𝟙 _ := by
      simpa only [geometricLevel_to_residue v a] using z.2.1
    have hπ : placeGeometricSpecialProjection v.1 (traitModel v X).hom ≫ (traitModel v X).hom =
        placeGeometricSpecialToResidueClosure v.1 (traitModel v X).hom ≫ (ts ≫ tA) := by
      simp only [placeGeometricSpecialProjection, Category.assoc, pullback.condition]
      rw [← Category.assoc, pullback.condition, Category.assoc]
    rw [traitModelPoint_over, traitCorrespondencePoint_eq_projection, Category.assoc, hπ,
      ← Category.assoc, hz, Category.id_comp]

end Langlands.Shimura.PEL.KottwitzPointCount
