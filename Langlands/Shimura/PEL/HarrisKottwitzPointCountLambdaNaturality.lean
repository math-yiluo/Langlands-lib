import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaNaturality
import Langlands.Shimura.Coefficients.EtaleInverseImageVaryingSystem

/-! # Naturality of the point-count coefficient comparison -/
noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open ModuleCat NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Cohomology
open Langlands.Geometry.EtaleInverseImage Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.Geometry Langlands.Geometry.EtaleCohomologyAction
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.KottwitzPointCount Langlands.Shimura.KottwitzUnramified
open scoped Pointwise

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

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
variable {p : ℕ} [Fact p.Prime]
variable {Dat : HarrisKottwitzPrimeLocalDatum D C p}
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
variable (ℓ : PrimeToFinitePlace p)

variable (lam : FinitePlacesAbove K ℓ.1)
variable (hProper : IntegralDivisionProperStatement Dat P hAway compatibility)
variable (hdiv : D.IsDivision) (hℓ : ℓ.1 ≠ rationalPrimePlace p)

private local instance (u : FinitePlacesAbove F (rationalPrimePlace p)) :
    u.1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := u.2
private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "Oλ" => CoefficientIntegers lam.1
local notation "shift" => cmGeometricExponentShift 1
local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
local notation "baseChange" =>
  ((cmConjugatePlaceModelIso E v).app (cmIntegralRepresentation hRep U).scheme.obj).inv
local notation "chosen" => cmIntegralTraitCoefficientModel ρ hRep hEtale w Kp dualityNaturality
  existence geometry hGen q hRigid ℓ U hProper hdiv hℓ
local notation "pointCoeff" => cmHarrisPointCountLambdaCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam v
local notation "pointModules" => cmHarrisPointCountLambdaModules Kp U ρ ℓ lam
local notation "sourceCovers" => EquivariantDiagram.reindex shift
  (cmIntegralTraitLambdaCovers Kp hRep hEtale (w).1 dualityNaturality existence geometry hGen
    q hRigid U ρ ℓ lam)
local notation "hSource" => fun i => cmIntegralTraitLambdaCovers_isFiniteGeometricTorsor Kp hRep
  hEtale (w).1 dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam ((shift).obj i)

/-- The uniformizer coefficient system on the conjugate integral model pulls
back to the complete point-count coefficient system. -/
def cmHarrisPointCountLambdaSystemIso {π : Oλ} (hπ : Irreducible π) :
    cmHarrisUniformizerReduction lam π (chosen).coefficients ⋙ inverseImage baseChange Oλ ≅
      (pointCoeff).coefficients :=
  Functor.isoWhiskerRight
    (cmIntegralTraitTameLambdaSystemIso Kp hRep hEtale w dualityNaturality existence geometry
      hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ) (inverseImage baseChange Oλ) ≪≫
  (etaleAssociatedVaryingSystemInverseImage baseChange Oλ sourceCovers hSource).app (pointModules)

@[simp] theorem cmHarrisPointCountLambdaSystemIso_hom_app {π : Oλ} (hπ : Irreducible π)
    (i : ℕᵒᵖ) :
    (cmHarrisPointCountLambdaSystemIso Kp hRep hEtale v dualityNaturality existence geometry
      hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ).hom.app i =
      (cmHarrisPointCountLambdaModelIso Kp hRep hEtale v dualityNaturality existence geometry
        hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ i).hom := rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
