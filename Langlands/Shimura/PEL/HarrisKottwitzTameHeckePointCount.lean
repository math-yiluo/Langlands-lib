import Langlands.Shimura.PEL.HarrisKottwitzConjugatePlaceFixedPointSum
import Langlands.Shimura.PEL.HarrisKottwitzPointCountFixedPointComparison
import Langlands.Shimura.PEL.HarrisKottwitzPointCountHeckeConjugateRestriction

/-! # The point count at a normal tame refinement -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount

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
variable {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat)

variable {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}
variable {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
variable {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
variable (hRep : IntegralRepresentabilityStatement Dat P hAway compatibility)
variable (hEtale : IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility)
variable (v : FinitePlacesAbove F (rationalPrimePlace p))
variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
variable (existence : RelativeDualSchemeExistenceStatement.{0})
variable (geometry : RelativeDualSchemeGeometryStatement.{0})
variable (hGen : GenericFibreComparisonStatement D C P dualityNaturality compatibility hAway Dat Kp)
variable (q : CMRepresentabilityStatement D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale)
variable (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h torsionFiniteEtale U.obj)

variable [Module.Finite ℚ A] {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (U : SmallTameLevel D p)
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1)

open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

variable (g : TameGroup D p)

local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
private local instance : (w).1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := (w).2
private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "Z" => cmSmallTameHeckeLevel U g
local notation "V" => cmSmallTameHeckeRefinement U g
local notation "forget" => cmSmallTameHeckeLeft U g
local notation "translate" => cmSmallTameHeckeRight U g
local notation "normalLeft" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le_base U g)
local notation "normalRight" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le U g) ≫ translate
local notation "wide" B:arg => Kp.smallProductLevelFunctor.obj B
local notation "b" => Kp.smallProductLevelFunctor.map (normalRight)
local notation "d" => (inverseOpposite (wide V).obj).subgroup.relIndex
  (heckeLevel (inverseOpposite (wide U).obj) (inverseOpposite (wide U).obj)
    (smallCMArrowElement D b)).subgroup

local notation "models" => cmIntegralTraitTower hRep (w).1
local notation "pointModels" => cmHarrisPointCountTraitTower hRep v
local notation "f" B:arg => ((models).obj B).hom
local notation "leg" c:arg => ((models).map c).left
local notation "overLeg" c:arg => Over.w ((models).map c)
local notation "baseLeg" c:arg => ((cmIntegralBaseTower hRep).map c).hom
local notation "geo" c:arg => placeGeometricSpecialFibreMap (w).1 (f _) (f _) (leg c) (overLeg c)
local notation "Λ" => FiniteCompletion K lam.1
local notation "hecke" => cmHarrisPointCountHeckeCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "rawPointSum" => traitFixedPointSum v ((pointModels).map (forget))
  ((pointModels).map (translate)) Λ (hecke).coefficientMap
local notation "conjugateCoefficient" => cmConjugatePlaceTraitCoefficient E v
  (baseLeg (forget)) (baseLeg (translate)) (hecke).coefficientMap
local notation "refined" => cmHarrisPointCountHeckeConjugateTraitRefinement Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g

/-- The point count of one tame double coset, divided by its coefficient transport scalar. -/
def cmHarrisTameHeckePointCount (j : ℕ) : Λ := rawPointSum j / (hecke).transportScalar

/-- The sum on the conjugate normal refinement equals the point count at the
original place times the refinement index and the coefficient transport scalar. -/
theorem cmHarrisPointCountHeckeConjugateRefinementSum_eq (j : ℕ)
    [Finite (fixedPoints (placeGeometricSpecialToResidueClosure (w).1 (f U))
      (geo (normalLeft)) (geo (normalRight)) (placeGeometricSpecialFrobenius (w).1 (f U) j))] :
    placeModelFixedPointSum (w).1 (f U) (f V) (leg (normalLeft)) (leg (normalRight))
        (overLeg (normalLeft)) (overLeg (normalRight)) Λ refined j =
      d • (cmHarrisTameHeckePointCount Kp hRep hEtale v dualityNaturality existence
        geometry hGen q hRigid U ρ ℓ lam g j * (hecke).transportScalar) := by
  calc
    _ = d • placeModelFixedPointSum (w).1 (f U) (f Z) (leg (forget)) (leg (translate))
            (overLeg (forget)) (overLeg (translate)) Λ conjugateCoefficient j :=
      cmIntegralTameHeckeFixedPointSum_refinement hRep (w).1 U g hEtale Kp
        dualityNaturality existence geometry hGen q hRigid Λ conjugateCoefficient j
    _ = d • traitFixedPointSum (w) ((models).map (forget)) ((models).map (translate))
        Λ conjugateCoefficient j :=
      congrArg (d • ·) (traitFixedPointSum_eq_placeModelFixedPointSum (w) Λ
        ((models).map (forget)) ((models).map (translate)) conjugateCoefficient j).symm
    _ = d • rawPointSum j := congrArg (d • ·)
      (traitFixedPointSum_conjugatePlace (E := E) v Λ (baseLeg (forget)) (baseLeg (translate))
        (hecke).coefficientMap j)
    _ = _ := congrArg (d • ·) (div_mul_cancel₀ _ (hecke).transportScalar_ne_zero).symm

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
