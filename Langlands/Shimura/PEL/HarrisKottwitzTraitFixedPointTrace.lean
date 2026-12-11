import Langlands.ClassFieldTheory.Global.LocalUnitPowers
import Langlands.Shimura.Coefficients.EtalePointFrameLifts
import Langlands.Shimura.PEL.HarrisKottwitzPointCountLatticeTrace
import Langlands.Shimura.PEL.HarrisKottwitzTraitFixedPointRefinement
import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.HenselianFinite

/-! # The trace at a represented Harris fixed point -/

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
open scoped TensorProduct

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 4000000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open private modelLevelMap from
  Langlands.Shimura.PEL.HarrisKottwitzPointCountCoefficients
open private leftLift_over from Langlands.Shimura.PEL.HarrisKottwitzTraitFixedPointLattice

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

local notation "W" => CompactOpenLevel.heckeLevel U U g
local notation "a₀" => CompactOpenLevel.heckeLeft U U g
local notation "b₀" => CompactOpenLevel.heckeRight U U g
local notation "a" => traitLevelMap v (RW.levelMap (a₀) RU)
local notation "b" => traitLevelMap v (RW.levelMap (b₀) RU)
local notation "levelMap" R:max f:max S:max =>
  modelLevelMap D (F₀ := F₀) (C := C) (Dat := Dat) v (P := P)
    (hAway := hAway) (compatibility := compatibility) R f S
local notation "T" r:max => (traitModel v (M.models r).scheme).left
local notation "refineMap" r:max => levelMap (M.models r) (CompactOpenLevel.inclusion (M.ref_le r)) RW
local notation "leftLift" r:max => levelMap (M.models r) (M.leftLift r) (L.models r) ≫ (L.modelIso r).inv
local notation "c" => IntegralRepresentation.traitAwayPoint v
local notation "B" => PrimeToFiniteAdeles p ⊗[ℚ] A
local notation "κ" => LocalResidueClosure v.1
local notation "Z" => Spec (.of κ)

local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace Z)

variable {D v ρ ℓ lam RU L g RW}
variable {m : ℕ} {z : traitCorrespondenceFixedPoints v a b m}
  (t : IntegralRepresentation.FixedTuple RW (a₀) (b₀) (traitGeometricFrobenius v m)
    (traitFixedPointHomEquiv v (RW.levelMap (a₀) RU) (RW.levelMap (b₀) RU) m z).1)

local notation "Oλ" => lam.1.adicCompletionIntegers Kcoeff
local notation "Kλ" => FiniteCompletion Kcoeff lam.1
local notation "Vλ" => Kλ ⊗[Kcoeff] Vcoeff
local notation "ell" => CompletionPadic.residuePrime ℓ.1
local notation "I" => IsLocalRing.maximalIdeal Oλ
local notation "Frame" => t.representative.tuple.AwayFrame hAway compatibility c
local notation "diagram" => PointCountLevelCoefficients.coefficients D v ρ ℓ lam RU L
local notation "operator" => traitFixedPointOperator v a b M.coefficientMap m z
local notation "s" r:max => M.fixedPointRefinementLift t η r

local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (IsLocalRing.ResidueField (CMIntegralTraitRing v.1))

local instance : IsStrictlyHenselianLocalRing κ := IsStrictlyHenselianLocalRing.of_isSepClosed κ

variable (η : Frame) (hη : t.representative.level.orbit c = TameOrbit.mk (W) (fun x => η.1 x))

/-- In the compatible first-leg frames, the local section diagram is the
positive-power reduction diagram of the coefficient lattice. -/
def PointCountHeckeCoefficients.fixedPointLatticeEvaluationIso :=
  let q := traitLegPoint v a z.1
  let l := fun r => s r ≫ leftLift r
  let hl := fun r => leftLift_over D v ρ ℓ lam RU L g RW M r (s r)
    (M.fixedPointRefinementLift_over t η hη r)
  let frames := fun r => etalePointFrameOfLift q (L.covers.action r).V (l r) (hl r)
  let ev := inverseImageAssociatedModuleEvaluationIso L.covers L.torsors L.modules q frames
    (etalePointFramesOfLifts_naturality q L.covers l hl (fun f =>
      M.fixedPointRefinementLift_left_transition t η f))
  (traitFixedPointSectionsIso v a b (diagram) m z ≪≫ ev) ≪≫ L.reduction

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
theorem PointCountHeckeCoefficients.fixedPointLatticeEvaluationIso_hom_app (r : ℕᵒᵖ) :
    (M.fixedPointLatticeEvaluationIso t η hη).hom.app r =
      PointCountHeckeCoefficients.fixedPointLiftEvaluation D v ρ ℓ lam RU L g RW M m z r (s r)
        (M.fixedPointRefinementLift_over t η hη r) := by
  let q := traitLegPoint v a z.1
  let l := fun r => s r ≫ leftLift r
  let hl := fun r => leftLift_over D v ρ ℓ lam RU L g RW M r (s r)
    (M.fixedPointRefinementLift_over t η hη r)
  let frames := fun r => etalePointFrameOfLift q (L.covers.action r).V (l r) (hl r)
  have he := inverseImageAssociatedModuleEvaluationIso_hom_app
    L.covers L.torsors L.modules q frames
    (etalePointFramesOfLifts_naturality q L.covers l hl (fun f =>
      M.fixedPointRefinementLift_left_transition t η f)) r
  simp only [PointCountHeckeCoefficients.fixedPointLatticeEvaluationIso, Iso.trans_hom,
    NatTrans.comp_app,
    PointCountHeckeCoefficients.fixedPointLiftEvaluation,
    PointCountLevelCoefficients.pointLiftEvaluation, Category.assoc]
  simpa only [Category.assoc] using
    congrArg (fun e => (traitFixedPointSectionsIso v a b (diagram) m z).hom.app r ≫
      e ≫ L.reduction.hom.app r) he

omit [IsCMField K] in
private theorem traitFrobeniusAway_eq_product {u : U.subgroup}
    (hu : ∀ x : B, t.traitFrobeniusAwayMap (η.1 (x * (g.unop.val.1 : B))) =
      η.1 (x * ((u.1⁻¹).unop.val.1 : B))) (x : B) :
    t.traitFrobeniusAwayMap (η.1 x) =
      η.1 (x * (((g * u.1)⁻¹).unop.val.1 : B)) := by
  have hg : ((g.unop⁻¹).val.1 : B) * (g.unop.val.1 : B) = 1 := (g.unop.val.1).inv_mul
  rw [show ((g * u.1)⁻¹).unop = g.unop⁻¹ * (u.1⁻¹).unop by simp [mul_inv_rev]]
  change t.traitFrobeniusAwayMap (η.1 x) =
    η.1 (x * (((g.unop⁻¹).val.1 : B) * ((u.1⁻¹).unop.val.1 : B)))
  simpa only [mul_assoc, hg, mul_one] using hu (x * ((g.unop⁻¹).val.1 : B))

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
include hη in
/-- The normalized fixed-point trace is the character of the ordinary
away element that represents virtual Frobenius in the chosen frame. -/
theorem PointCountHeckeCoefficients.exists_fixedPointTrace_eq :
    ∃ u : U.subgroup,
      (∀ x : B, t.traitFrobeniusAwayMap (η.1 x) =
        η.1 (x * (((g * u.1)⁻¹).unop.val.1 : B))) ∧
      lambdaTrace Kλ (operator) / M.transportScalar =
        LinearMap.trace Kλ (Vλ) (tameLambdaAction D ρ ℓ lam (g * u.1)).toLinearMap := by
  obtain ⟨u, hu, hdeck⟩ := M.exists_fixedPointRefinementLift_deck t η hη
  refine ⟨u, traitFrobeniusAway_eq_product t η hu, ?_⟩
  let : L.lattice.IsLattice Kλ := L.isLattice
  let : IsAdicComplete I Oλ :=
    Langlands.ClassFieldTheory.Global.isAdicComplete_adicCompletionIntegers lam.1
  let : IsAdicComplete I L.lattice :=
    ValuationTheory.DiscreteValuationField.isAdicComplete_of_moduleFinite _
  let f := PointCountHeckeCoefficients.fixedPointLatticeTransport D v ρ ℓ lam RU L g RW M u
  let F : Vλ →ₗ[Kλ] Vλ := M.transportScalar • (tameLambdaAction D ρ ℓ lam (g * u.1)).toLinearMap
  have hF (x : L.lattice) : (f x : Vλ) = F x := by
    change (f x : Vλ) = (ell : Kλ) ^ M.scaleExponent • tameLambdaAction D ρ ℓ lam (g * u.1) x.1
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact PointCountHeckeCoefficients.fixedPointLatticeTransport_apply D v ρ ℓ lam RU L g RW M u x
  have htrace := lambdaTrace_eq_of_latticeEvaluation Kλ L.lattice (operator)
    (M.fixedPointLatticeEvaluationIso t η hη) f F hF (fun r => by
      rw [M.fixedPointLatticeEvaluationIso_hom_app t η hη r]
      exact PointCountHeckeCoefficients.fixedPointLiftEvaluation_intertwines D v ρ ℓ lam RU L g RW M
        m z r (s r) (M.fixedPointRefinementLift_over t η hη r) u (hdeck r))
  apply (div_eq_iff M.transportScalar_ne_zero).mpr
  exact htrace.trans (by simp only [F, map_smul, smul_eq_mul, mul_comm])

end Langlands.Shimura.PEL.KottwitzPointCount
