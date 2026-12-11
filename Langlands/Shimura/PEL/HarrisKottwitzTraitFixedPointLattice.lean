import Langlands.Shimura.PEL.HarrisKottwitzTraitLocalOperator
import Langlands.Shimura.PEL.HarrisKottwitzTraitPointPullback

/-! # Lattice reduction of the Harris fixed-point coefficient operator -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Geometry Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.Coefficients Langlands.Coefficients.AdicSystem
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open private modelLevelMap reducedTransport from
  Langlands.Shimura.PEL.HarrisKottwitzPointCountCoefficients

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
  [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀)}
  {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove K (rationalPrimePlace p))
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  {P : Prerequisites.{0}} {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
  {h : RationalProfiniteIntegerAdeleComparison}
  {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
  {Kcoeff : Type} [Field Kcoeff] [NumberField Kcoeff]
  {Vcoeff : Type} [AddCommGroup Vcoeff] [Module Kcoeff Vcoeff] [Module.Finite Kcoeff Vcoeff]
  (ρ : (D.rationalInvolution.baseChange Kcoeff).AlgebraicRepresentation Vcoeff)
  (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove Kcoeff ℓ.1)
  {U : TameLevel D p} (RU : IntegralRepresentation Dat P hAway compatibility U)
  (L : PointCountLevelCoefficients D (F₀ := F₀) (C := C) (Dat := Dat) v ρ ℓ lam RU)
  (g : TameGroup D p)
  (RW : IntegralRepresentation Dat P hAway compatibility (CompactOpenLevel.heckeLevel U U g))
  (M : PointCountHeckeCoefficients D v ρ ℓ lam RU L g RW)

local notation "Oλ" => lam.1.adicCompletionIntegers Kcoeff
local notation "ell" => CompletionPadic.residuePrime ℓ.1
local notation "red" r:max => powerReduction (IsLocalRing.maximalIdeal Oλ) (Opposite.unop r + 1)
local notation "levelMap" R:max f:max S:max =>
  modelLevelMap D (F₀ := F₀) (τ₀ := τ₀) (C := C) v (Dat := Dat) (P := P)
    (hAway := hAway) (compatibility := compatibility) R f S
local notation "a" => traitLevelMap v (RW.levelMap (CompactOpenLevel.heckeLeft U U g) RU)
local notation "b" => traitLevelMap v (RW.levelMap (CompactOpenLevel.heckeRight U U g) RU)
local notation "T" r:max => (traitModel v (M.models r).scheme).left
local notation "refineMap" r:max => levelMap (M.models r) (CompactOpenLevel.inclusion (M.ref_le r)) RW
local notation "leftLift" r:max => levelMap (M.models r) (M.leftLift r) (L.models r) ≫ (L.modelIso r).inv
local notation "rightLift" r:max => levelMap (M.models r) (M.rightLift r) (L.models r) ≫ (L.modelIso r).inv
local notation "diagram" =>
  PointCountLevelCoefficients.coefficients D (F₀ := F₀) (C := C) (Dat := Dat) v ρ ℓ lam RU L
local notation "κ" => LocalResidueClosure v.1
local notation "Z" => Spec (CommRingCat.of κ)
local notation "frobenius" j:max => localResidueSpectrumMap v.1 (geometricFrobeniusLift v.1 ^ j)
local notation "evaluate" => PointCountLevelCoefficients.pointLiftEvaluation D v ρ ℓ lam RU L
local notation "scaledTransport" r:max =>
  reducedTransport D (F₀ := F₀) (C := C) (Dat := Dat) v ρ ℓ lam RU L g
    (ell ^ M.scaleExponent) M.preservesLattice r

local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (IsLocalRing.ResidueField (CMIntegralTraitRing v.1))

local instance : IsStrictlyHenselianLocalRing κ := IsStrictlyHenselianLocalRing.of_isSepClosed κ

local instance (j : ℕ) : IsIso (frobenius j) :=
  (Scheme.Spec.mapIso
    (localResidueAction v.1 (geometricFrobeniusLift v.1 ^ j)).toRingEquiv.toCommRingCatIso.op).isIso_hom

/-- Multiply by the deck action on the lattice and then apply the scaled
Hecke lattice transport. -/
def PointCountHeckeCoefficients.fixedPointLatticeTransport (u : U.subgroup) :
    L.lattice →ₗ[Oλ] L.lattice :=
  (latticeTransport D ρ ℓ lam L.lattice g (ell ^ M.scaleExponent) M.preservesLattice).comp
    (latticeTransport D ρ ℓ lam L.lattice u.1 1 (fun x => by simpa using L.stable u x))

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
/-- On the lattice inside the ambient vector space, the composed transport
is the scaled action of the product of the Hecke and deck elements. -/
theorem PointCountHeckeCoefficients.fixedPointLatticeTransport_apply
    (u : U.subgroup) (x : L.lattice) :
    (PointCountHeckeCoefficients.fixedPointLatticeTransport D v ρ ℓ lam RU L g RW M u x).1 =
      ell ^ M.scaleExponent • tameLambdaAction D ρ ℓ lam (g * u.1) x.1 := by
  change ell ^ M.scaleExponent •
      tameLambdaAction D ρ ℓ lam g (1 • tameLambdaAction D ρ ℓ lam u.1 x.1) = _
  rw [map_mul, LinearEquiv.mul_apply, one_smul]

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
private theorem leftLift_over (r : ℕᵒᵖ) (s : Z ⟶ T r) {q : Z ⟶ (traitModel v RW.scheme).left}
    (hs : s ≫ refineMap r = q) : (s ≫ leftLift r) ≫ (L.covers.action r).V.hom = q ≫ (a).left := by
  change (s ≫ leftLift r) ≫ (L.covers.obj.obj r).hom =
    q ≫ levelMap RW (CompactOpenLevel.heckeLeft U U g) RU
  rw [Category.assoc, M.left_over r, ← Category.assoc, hs]

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
private theorem rightLift_over (r : ℕᵒᵖ) (s : Z ⟶ T r) {q : Z ⟶ (traitModel v RW.scheme).left}
    (hs : s ≫ refineMap r = q) : (s ≫ rightLift r) ≫ (L.covers.action r).V.hom = q ≫ (b).left := by
  change (s ≫ rightLift r) ≫ (L.covers.obj.obj r).hom =
    q ≫ levelMap RW (CompactOpenLevel.heckeRight U U g) RU
  rw [Category.assoc, M.right_over r, ← Category.assoc, hs]

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
private theorem pointSections_transport_of_lift
    (r : ℕᵒᵖ) (s : Z ⟶ T r) {q : Z ⟶ (traitModel v RW.scheme).left}
    (hs : s ≫ refineMap r = q) :
    (correspondencePointSectionsMap M.coefficientMap q).app r ≫
        evaluate (q ≫ (a).left) r (s ≫ leftLift r)
          (leftLift_over D v ρ ℓ lam RU L g RW M r s hs) =
      evaluate (q ≫ (b).left) r (s ≫ rightLift r)
          (rightLift_over D v ρ ℓ lam RU L g RW M r s hs) ≫ scaledTransport r := by
  subst q
  exact PointCountHeckeCoefficients.pointSections_transport D v ρ ℓ lam RU L g RW M r s

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
private theorem deck_scaledTransport_reduction (r : ℕᵒᵖ) (u : U.subgroup) :
    ((L.modules.action r).ρ (L.quotient r u)).asHom ≫ scaledTransport r ≫ L.reduction.hom.app r =
      L.reduction.hom.app r ≫ (red r).map (ModuleCat.ofHom
        (PointCountHeckeCoefficients.fixedPointLatticeTransport D v ρ ℓ lam RU L g RW M u)) := by
  let F := red r
  let N := (successorReductionSystem (ModuleCat.of Oλ L.lattice)).obj r
  let e := L.reduction.hom.app r
  let d := (L.modules.ρ r (L.quotient r u)).asHom
  let δ := ModuleCat.ofHom (R := Oλ) (X := L.lattice) (Y := L.lattice)
    (latticeTransport D ρ ℓ lam L.lattice u.1 1 (fun x => by simpa using L.stable u x))
  let t := ModuleCat.ofHom (R := Oλ) (X := L.lattice) (Y := L.lattice)
    (latticeTransport D ρ ℓ lam L.lattice g (ell ^ M.scaleExponent) M.preservesLattice)
  let transport : N ⟶ N := F.map t
  have hd : d ≫ e = e ≫ F.map δ := L.reduction_action r u
  have ht : transport ≫ L.reduction.inv.app r ≫ e = transport :=
    (congrArg (transport ≫ ·) (L.reduction.inv_hom_id_app r)).trans (Category.comp_id transport)
  change d ≫ (e ≫ transport ≫ L.reduction.inv.app r) ≫ e = e ≫ F.map (δ ≫ t)
  calc
    _ = (d ≫ e) ≫ (transport ≫ L.reduction.inv.app r ≫ e) := by simp only [Category.assoc]
    _ = (e ≫ F.map δ) ≫ transport := congrArg₂ (· ≫ ·) hd ht
    _ = e ≫ F.map (δ ≫ t) := by rw [F.map_comp, Category.assoc]

local notation "point" y:max => traitCorrespondencePoint v (y).1
local notation "sectionsIsoAt" j:max y:max => traitFixedPointSectionsIso v a b (diagram) j y
local notation "operatorAt" j:max y:max => traitFixedPointOperator v a b M.coefficientMap j y

/-- Evaluation at a lifted fixed point in the first-leg frame, followed by
the identification of the coefficient module with the lattice reduction. -/
def PointCountHeckeCoefficients.fixedPointLiftEvaluation
    (j : ℕ) (y : traitCorrespondenceFixedPoints v a b j)
    (r : ℕᵒᵖ) (s : Z ⟶ T r) (hs : s ≫ refineMap r = point y) :=
  (sectionsIsoAt j y).hom.app r ≫
    evaluate (traitLegPoint v a y.1) r (s ≫ leftLift r)
      (leftLift_over D v ρ ℓ lam RU L g RW M r s hs) ≫ L.reduction.hom.app r

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
/-- The operator of the trait fixed-point formula acts in the first-leg
frame by the reduction of the scaled Hecke action after the deck action. -/
theorem PointCountHeckeCoefficients.fixedPointLiftEvaluation_intertwines
    (j : ℕ) (y : traitCorrespondenceFixedPoints v a b j)
    (r : ℕᵒᵖ) (s : Z ⟶ T r) (hs : s ≫ refineMap r = point y) (u : U.subgroup)
    (hu : frobenius j ≫ (s ≫ leftLift r) ≫
      ((L.covers.action r).ρ (L.quotient r u)).asHom.left = s ≫ rightLift r) :
    let e := PointCountHeckeCoefficients.fixedPointLiftEvaluation D v ρ ℓ lam RU L g RW M j y r s hs
    (operatorAt j y).app r ≫ e = e ≫ (red r).map (ModuleCat.ofHom
      (PointCountHeckeCoefficients.fixedPointLatticeTransport D v ρ ℓ lam RU L g RW M u)) := by
  have ho := congrArg (fun t => t.app r)
    (traitFixedPointOperator_intertwines v a b M.coefficientMap j y)
  simp only [NatTrans.comp_app] at ho
  have ht := pointSections_transport_of_lift D v ρ ℓ lam RU L g RW M r s hs
  have hp := PointCountLevelCoefficients.pointLiftEvaluation_pullback D v ρ ℓ lam RU L
    (traitLegPoint v a y.1) (traitLegPoint v b y.1) (frobenius j)
    (inverseFrobenius_traitLegPoint v a b j y) r
    (s ≫ leftLift r) (s ≫ rightLift r)
    (leftLift_over D v ρ ℓ lam RU L g RW M r s hs)
    (rightLift_over D v ρ ℓ lam RU L g RW M r s hs) (L.quotient r u) hu
  dsimp only [PointCountHeckeCoefficients.fixedPointLiftEvaluation]
  rw [reassoc_of% ho, reassoc_of% ht, reassoc_of% hp]
  simp only [Category.assoc, deck_scaledTransport_reduction D v ρ ℓ lam RU L g RW M r u]

end Langlands.Shimura.PEL.KottwitzPointCount
