import Langlands.Shimura.PEL.HarrisKottwitzTameHeckeLefschetz
import Langlands.Shimura.PEL.HarrisKottwitzTameHeckeTrace
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountTestComparison

/-! # Weighted away Hecke traces and point counts -/

noncomputable section

universe wS wR

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.CategoryTheory NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.GaloisRepresentation Langlands.Geometry.EtaleDerivedSections
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.Coefficients Langlands.Shimura.DecompositionGroupAction
open Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.LevelHecke
open Langlands.Shimura.HeckeMultiplicityGaloisRepresentation (fixedVectorsHeckeMap)
open Langlands.Shimura.KottwitzGlobal (awayHeckeLabel)
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.SmallLevelGaloisTower
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
variable {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}
variable {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
variable (existence : RelativeDualSchemeExistenceStatement.{0})
variable (geometry : RelativeDualSchemeGeometryStatement.{0})
variable (q : CMRepresentabilityStatement D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale)
variable (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h torsionFiniteEtale U.obj)
variable [Module.Finite ℚ A] {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat) (U : SmallTameLevel D p)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1)

local notation "Xbar" B:arg => (cmGeometricSchemeTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q).obj B
local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ.1
variable [∀ B : SmallCMLevel D, HasDerivedCategory.{wS} (ModuleSheaf (Xbar B) Rcoeff)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)]

local notation "Λ" => FiniteCompletion K lam.1
local notation "extendedTower" i:arg => cmHarrisLambdaTowerExtendScalars D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  q ℓ.1 ρ existence geometry hRigid lam i Λ
local notation "towerTrace(" B ", " i ", " s ", " c ", " γ ")" =>
  cmHarrisTowerFixedHeckeGaloisTrace D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
    q ρ existence geometry hRigid B ℓ.1 lam i s c γ

local notation "σ" => D.rationalInvolution
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "Gaway" => (σ).PrimeToPoints p
local notation "wide" => Kp.smallProductLevelFunctor.obj U
local notation "label" => awayHeckeLabel p σ

omit [IsCMField F] in
/-- The opposite inverse of an away representative gives the ordinary adelic label
with unit component at `p`. -/
theorem cmHarrisTameHeckeAdelicElement_op_inv (x : Gaway) :
    cmHarrisTameHeckeAdelicElement Kp U (MulOpposite.op x⁻¹) = label x := by
  let split := (σ).finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero
  apply (localSplit p σ).injective
  rw [show localSplit p σ (label x) = (1, x) from (localSplit p σ).apply_symm_apply _]
  rw [cmHarrisTameHeckeAdelicElement, smallCMArrowElement]
  change localSplit p σ ((split.symm (1, (MulOpposite.unop (1 * MulOpposite.op x⁻¹))))⁻¹) = _
  rw [one_mul, MulOpposite.unop_op, ← map_inv]
  change localSplit p σ (split.symm (1⁻¹, (x⁻¹)⁻¹)) = _
  rw [inv_one, inv_inv, localSplit_apply]
  change (dividingLocalEquiv p σ (split (split.symm (1, x))).1,
    (split (split.symm (1, x))).2) = (1, x)
  simp only [ContinuousMulEquiv.apply_symm_apply, map_one]

omit [Fact p.Prime] in
private theorem towerTrace_sum_singleton (B : SmallCMLevel D) (i : ℕ)
    (s : Finset Gf) (c : Gf → K) (γ : Field.absoluteGaloisGroup F) :
    towerTrace(B, i, s, c, γ) = ∑ a ∈ s, algebraMap K Λ (c a) *
      towerTrace(B, i, {a}, (fun _ => 1), γ) := by
  let J := inverseOpposite B.obj
  let M := fixedVectors (extendedTower i).V.representation J.subgroup
  let gal : M →ₗ[Λ] M := (fixedVectorsHeckeMap J.subgroup ((extendedTower i).ρ γ).asHom).restrictScalars Λ
  let traceHecke : LevelHeckeAlgebra Λ J.subgroup →ₗ[Λ] Λ :=
    (LinearMap.trace Λ M).comp ((LinearMap.lcomp Λ M gal).comp
      (Algebra.lsmul Λ Λ M).toLinearMap)
  change traceHecke (levelHeckeCombination J Λ s c) = ∑ a ∈ s, algebraMap K Λ (c a) •
    traceHecke (levelHeckeCombination J Λ {a} (fun _ => (1 : K)))
  simp only [levelHeckeCombination, map_sum, map_smul, Finset.sum_singleton, map_one, one_smul]

variable {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
variable (hRep : IntegralRepresentabilityStatement Dat P hAway compatibility)
variable (hEtale : IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility)
variable (hGen : GenericFibreComparisonStatement D C P dualityNaturality compatibility hAway Dat Kp)
variable (v : FinitePlacesAbove F (rationalPrimePlace p))

local notation "w" => (placeConj (E := E) (rationalPrimePlace p) v).1
local notation "frob" => localRestriction w
  (chosenClosureEmbedding (FinitePlace.embedding (K := F) w)) (geometricFrobeniusLift w)
local notation "transporter" x:arg => MulOpposite.op ((x : Gaway)⁻¹)
local notation "pointCount(" x ", " j ")" => cmHarrisTameHeckePointCount Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam (transporter x) j
local notation "lefNumber(" x ", " j ")" =>
  cmHarrisTameHeckeLefschetzNumber (P := P) Kp v dualityNaturality
    existence geometry q hRigid U ρ ℓ lam (transporter x) j

/-- The normalized fixed-point counts of the away double cosets, weighted by the
coefficients of the Hecke combination. -/
def cmHarrisAwayHeckePointCount (s : Finset Gaway) (c : Gaway → K) (j : ℕ) : Λ :=
  ∑ x ∈ s, algebraMap K Λ (c x) * pointCount(x, j)

/-- The alternating trace of the inserted away Hecke combination equals its
weighted point count when the normalized Lefschetz identity holds for its double cosets. -/
theorem cmHarrisTowerFixedHeckeGaloisTrace_eq_awayPointCount
    (s : Finset Gaway) (c : Gaway → K) (j : ℕ)
    (hPoint : ∀ x ∈ s, lefNumber(x, j) = pointCount(x, j)) :
    ∑ i : Fin (2 * (n - 1) + 1), (-1 : Λ) ^ i.val *
        towerTrace(wide, i.val, s.map label, (fun a => c ((localSplit p σ a).2)), frob ^ j) =
      cmHarrisAwayHeckePointCount (P := P) dualityNaturality existence geometry q hRigid ρ
        Kp U ℓ lam hRep hEtale hGen v s c j := by
  calc
    _ = ∑ i : Fin (2 * (n - 1) + 1), ∑ x ∈ s, algebraMap K Λ (c x) *
        ((-1 : Λ) ^ i.val * towerTrace(wide, i.val, {label x}, (fun _ => 1), frob ^ j)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [towerTrace_sum_singleton (P := P) dualityNaturality existence geometry q hRigid ρ ℓ lam,
        Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show localSplit p σ (label x) = (1, x) from (localSplit p σ).apply_symm_apply _,
        mul_left_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.mul_sum, ← cmHarrisTameHeckeAdelicElement_op_inv Kp U x,
        ← cmHarrisTameHeckeLefschetzNumber_eq_heckeGaloisTrace (P := P) dualityNaturality
          existence geometry q hRigid ρ Kp U (transporter x) v ℓ lam j, hPoint x hx]

section LefschetzFormula

attribute [local instance] HasDerivedCategory.standard

/-- The Lefschetz formula on the integral models identifies the alternating
tower trace of the inserted away combination with its weighted point count. -/
theorem cmHarrisTowerFixedHeckeGaloisTrace_eq_awayPointCount_of_lefschetz
    (B : FrobeniusCorrespondenceLefschetzStatement.{0, 1, 1, 1})
    (hProper : IntegralDivisionProperStatement Dat P hAway compatibility)
    (hdiv : D.IsDivision) (hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (hℓ : ℓ.1 ≠ rationalPrimePlace p) (s : Finset Gaway) (c : Gaway → K) (j : ℕ) (hj : 0 < j) :
    ∑ i : Fin (2 * (n - 1) + 1), (-1 : Λ) ^ i.val *
        towerTrace(wide, i.val, s.map label, (fun a => c ((localSplit p σ a).2)), frob ^ j) =
      cmHarrisAwayHeckePointCount (P := P) dualityNaturality existence geometry q hRigid ρ
        Kp U ℓ lam hRep hEtale hGen v s c j := by
  apply cmHarrisTowerFixedHeckeGaloisTrace_eq_awayPointCount
  intro x _
  exact cmHarrisTameHeckeLefschetzNumber_eq_pointCount Kp hRep hEtale v dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam (transporter x) hProper hdiv hℓ B hdiv hn j hj

end LefschetzFormula

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
