import Langlands.Shimura.PEL.HarrisKottwitzPointCountHeckeModuleTransport
import Langlands.Shimura.Coefficients.EtaleInverseImageVaryingSystem

/-! # Tame Hecke transport of point-count coefficient sheaves -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.Global.AdelicFunctoriality
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients Langlands.GaloisRepresentation
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite

set_option autoImplicit false
set_option Elab.async false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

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
variable {Vcoeff : Type} [AddCommGroup Vcoeff] [Module K Vcoeff] [Module.Finite K Vcoeff]
variable (U : SmallTameLevel D p)
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation Vcoeff)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1) (g : TameGroup D p)
variable (v : FinitePlacesAbove F (rationalPrimePlace p))

open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Shimura.PEL.KottwitzPointCount

private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "Oλ" => CoefficientIntegers lam.1
local notation "Modλ" => ModuleCat.{0} Oλ
local notation "repr" U:arg => cmIntegralRepresentation hRep U
local notation "W" => cmSmallTameHeckeLevel U g
local notation "tower" => cmHarrisPointCountTraitTower hRep v
local notation "X" => ((tower).obj U).left
local notation "Z" => ((tower).obj W).left
local notation "leftLeg" => ((tower).map (cmSmallTameHeckeLeft U g)).left
local notation "rightLeg" => ((tower).map (cmSmallTameHeckeRight U g)).left
local notation "coeff" => cmHarrisPointCountLambdaCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam v
local notation "diagram" => (coeff).coefficients D v ρ ℓ lam (repr U)
local notation "frameGroups" => cmHarrisPointCountHeckeFrameGroups Kp U ρ ℓ lam g
local notation "frameCovers" => cmHarrisPointCountHeckeFrameCovers Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "frameTorsors" => cmHarrisPointCountHeckeFrameCover_isFiniteGeometricTorsor Kp
  hRep hEtale dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "leftGroupMap" => cmHarrisPointCountHeckeLeftFrameGroupMap Kp U ρ ℓ lam g
local notation "rightGroupMap" => cmHarrisPointCountHeckeRightFrameGroupMap Kp U ρ ℓ lam g
local notation "leftFrameMaps" => cmHarrisPointCountHeckeLeftFrameMaps Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "rightFrameMaps" => cmHarrisPointCountHeckeRightFrameMaps Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "pulled" f:arg => (etaleTorsorDiagramPullback f (coeff).groups).obj (coeff).covers
local notation "frames" => etaleAssociatedVaryingSystemFunctor (R := Oλ) Z frameCovers frameTorsors
local notation "restrict" φ:arg => EquivariantDiagram.groupRestriction Modλ φ

/-- The inverse image along a Hecke leg descends from the common frame
cover with the coefficient action restricted along the leg's deck-group map. -/
def cmHarrisPointCountHeckeLegIso (f : Z ⟶ X) (φ : frameGroups ⟶ (coeff).groups)
    (a : frameCovers ⟶ (EquivariantDiagram.groupRestriction (Z).Etale φ).obj (pulled f)) :
    diagram ⋙ inverseImage f Oλ ≅ (frames).obj ((restrict φ).obj (coeff).modules) :=
  (etaleAssociatedVaryingSystemInverseImage f Oλ (coeff).covers (coeff).torsors).app
    (coeff).modules ≪≫
  (etaleAssociatedVaryingGroupCoverIso Z Oλ φ frameCovers (pulled f) a frameTorsors
    (etaleTorsorDiagramPullback_isFiniteGeometricTorsor f (coeff).groups
      (coeff).covers (coeff).torsors)).app (coeff).modules

local notation "legIso" f:arg φ:arg a:arg => cmHarrisPointCountHeckeLegIso Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v f φ a

variable (m : ℕ) (hm : ∀ x : (coeff).lattice, m • tameLambdaAction D ρ ℓ lam g x.1 ∈ (coeff).lattice)

local notation "latticeMap" => cmHarrisPointCountHeckeModuleTransport Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v m hm

/-- The sheaf map of the scaled tame Hecke transport, from the transporter
leg to the forgetting leg, with all congruence transitions respected. -/
def cmHarrisPointCountHeckeCoefficientMap :
    diagram ⋙ inverseImage rightLeg Oλ ⟶ diagram ⋙ inverseImage leftLeg Oλ :=
  (legIso rightLeg rightGroupMap rightFrameMaps).hom ≫ (frames).map (latticeMap) ≫
    (legIso leftLeg leftGroupMap leftFrameMaps).inv

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

