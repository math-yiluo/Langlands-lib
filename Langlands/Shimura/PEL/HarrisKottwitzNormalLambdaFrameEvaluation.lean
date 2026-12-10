import Langlands.Shimura.PEL.HarrisKottwitzNormalLambdaFrameProjection
import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaGenericEvaluation
import Langlands.Shimura.Coefficients.EtaleFrameEvaluationDetection

/-! # The single-place scalar projection on a normal transport frame -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open ModuleCat NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleCohomologyAction
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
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

private local instance : v.1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := v.2
private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "wide" V:arg => Kp.smallProductLevelFunctor.obj V
local notation "schemes" => cmSchemeTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q
local notation "j" => cmIntegralTraitGenericInclusion hRep v.1 Kp
  dualityNaturality existence geometry hGen q U
local notation "cover" => cmHarrisNormalLefschetzFrameCover D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  q existence geometry hRigid

variable {V T : SmallCMLevel D} {s t : ℕ}
variable (f : (⟨V, s⟩ : CMScaledLevel D ρ ℓ.1) ⟶ ⟨Kp.smallProductLevelFunctor.obj U, t⟩)

local notation "leg" => (schemes).map f.hom
local notation "datum" k:arg => cmHarrisTransportDatum D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q existence geometry
  hRigid ℓ.1 ρ f (le_refl k) leg rfl
local notation "lift" k:arg hT:arg b:arg => cmHarrisTransportFrameLift D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q ρ ℓ.1
  existence geometry hRigid f k hT b
local notation "sourceLift" k:arg hT:arg b:arg => (lift k hT b) ≫ (datum k).toSource
local notation "localLift" k:arg hT:arg b:arg => cmHarrisTransportFrameLambdaLift Kp hRep
  hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam f k hT b
local notation "scalarLift" k:arg b:arg => cmIntegralTraitTameLambdaGenericFrameLift Kp hRep
  hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam leg k b

section Lift

variable (k : ℕ) (hT : T.obj.subgroup ≤ (cmScaledTransportLevel D ℓ.1 ρ f k k).obj.subgroup)
variable {Q : ((schemes).obj V).Etale}
variable (b : Q ⟶ cover (hT.trans (cmScaledTransportLevel_le D ℓ.1 ρ f k k)))

/-- Projecting the rational source lift of a normal transport frame gives
the single-place lift of that frame. -/
theorem cmHarrisTransportFrameLambdaLift_eq_genericFrameLift :
    localLift k hT b = scalarLift k (sourceLift k hT b) :=
  rfl

end Lift

local notation "R" => HarrisCoefficientIntegers K ℓ.1
local notation "Oλ" => CoefficientIntegers lam.1
local notation "ev" =>
  Pi.evalRingHom (fun l : FinitePlacesAbove K ℓ.1 => CoefficientIntegers l.1) lam
local notation "m" => harrisCoefficientPrime ℓ.1
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ.1
local notation "fullLevel" k:arg => cmHarrisTameCoefficientLevel Kp ρ ℓ U m hm k

private local instance (k : ℕ) :
    ((fullLevel k).obj.subgroup.subgroupOf U.obj.subgroup).Normal :=
  cmHarrisTameCoefficientLevel_normal Kp ρ ℓ U m hm k

local notation "rationalCover" k:arg =>
  (cmHarrisCoefficientEtaleDiagram D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q (wide U)
    ρ ℓ.1 m hm existence geometry (hRigid (wide U))).action (op k)
local notation "rationalAction" k:arg =>
  (cmHarrisCoefficientDiagram D ρ ℓ.1 (wide U) m hm).action (op k)
local notation "fullAction" k:arg => cmHarrisTameFullStageAction Kp U ρ ℓ k
local notation "lambdaCover" k:arg =>
  (cmIntegralTraitLambdaCovers Kp hRep hEtale v.1 dualityNaturality existence geometry hGen q
    hRigid U ρ ℓ lam).action (op k)
local notation "lambdaAction" k:arg =>
  (congruenceCoefficientDiagram (IsLocalRing.maximalIdeal Oλ)
    (cmHarrisTameLambdaLatticeAction Kp U ρ ℓ lam)).action (op k)
local notation "lambdaGeneric" k:arg =>
  (etaleTorsorPullbackFunctor j _).obj (lambdaCover k)
local notation "I" => inverseImage leg R
local notation "J" => inverseImage leg Oλ
local notation "res" => ModuleCat.restrictScalars.{0} ev
local notation "η" => sheafExtensionUnit ev ((schemes).obj V)
local notation "γ" => constantRestrictScalarsIso (Scheme.smallEtaleTopology ((schemes).obj V)) ev
local notation "Const" => constantSheaf (Scheme.smallEtaleTopology ((schemes).obj V)) (ModuleCat.{0} R)
local notation "κ" k:arg => (inverseImageConstantAssociatedMap j Oλ (lambdaCover k)).app
  (lambdaAction k)
local notation "Feval" k:arg hT:arg b:arg =>
  inverseImageAssociatedSectionEvaluation leg (rationalCover k) (rationalAction k)
    (sourceLift k hT b)

section SectionEvaluation

variable (k : ℕ) (hT : T.obj.subgroup ≤ (cmScaledTransportLevel D ℓ.1 ρ f k k).obj.subgroup)
variable {Q : ((schemes).obj V).Etale}
variable (b : Q ⟶ cover (hT.trans (cmScaledTransportLevel_le D ℓ.1 ρ f k k)))

/-- Evaluate sections of the two inverse images of the single-place
associated sheaf in the projected source frame. -/
def cmHarrisTransportFrameLambdaSectionEvaluation :=
  ((J).map (κ k)).hom.app (op Q) ≫
    inverseImageAssociatedSectionEvaluation leg (lambdaGeneric k) (lambdaAction k) (localLift k hT b)

local notation "evaluate" => cmHarrisTransportFrameLambdaSectionEvaluation Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam f k hT b

/-- The projected source frame identifies the section module with that of the
constant coefficient sheaf on the chart. -/
theorem cmHarrisTransportFrameLambdaSectionEvaluation_isIso : IsIso (evaluate) := by
  let ht := cmIntegralTraitLambdaCovers_isFiniteGeometricTorsor Kp hRep hEtale v.1
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam (op k)
  let e := (inverseImageConstantAssociatedIso j Oλ (lambdaCover k) ht).app (lambdaAction k)
  have : IsIso (((J).map e.hom).hom.app (op Q)) :=
    inferInstanceAs (IsIso (((sheafToPresheaf _ _).map ((J).map e.hom)).app (op Q)))
  have := inverseImageAssociatedSectionEvaluation_isIso leg (lambdaGeneric k)
    (IsFiniteGeometricTorsor.pullback j (lambdaCover k) ht) (lambdaAction k) (localLift k hT b)
  change IsIso ((((J).map e.hom).hom.app (op Q)) ≫
    inverseImageAssociatedSectionEvaluation leg (lambdaGeneric k) (lambdaAction k) (localLift k hT b))
  infer_instance

end SectionEvaluation

local notation "Leval" k:arg hT:arg b:arg => cmHarrisTransportFrameLambdaSectionEvaluation Kp
  hRep hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam f k hT b

variable (hProper : IntegralDivisionProperStatement Dat P hAway compatibility)
variable (hdiv : D.IsDivision) (hℓ : ℓ.1 ≠ rationalPrimePlace p)
variable (i : ℕᵒᵖ)
local notation "k" => i.unop + 1
local notation "rationalSheaf" => (etaleAssociatedFunctor ((schemes).obj (wide U))
  (rationalCover k)).obj (rationalAction k)
local notation "projection" hπ:max => cmIntegralTraitTameLambdaGenericProjection Kp
  hRep hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ i
local notation "adjoint" hπ:max => (ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} ev).homEquiv
  (fullAction k).V (lambdaAction k).V (cmHarrisTameLambdaStageQuotient Kp U ρ ℓ lam hπ k).hom

set_option maxHeartbeats 3200000 in
/-- On a chart of a normal transport cover, the generic scalar projection
after the extension unit is the adjoint coefficient map. -/
theorem cmIntegralTraitTameLambdaGenericProjection_transportSectionEvaluation
    {π : Oλ} (hπ : Irreducible π)
    (hT : T.obj.subgroup ≤ (cmScaledTransportLevel D ℓ.1 ρ f k k).obj.subgroup)
    {Q : ((schemes).obj V).Etale}
    (b : Q ⟶ cover (hT.trans (cmScaledTransportLevel_le D ℓ.1 ρ f k k))) :
    ((η).app ((I).obj rationalSheaf)).hom.app (op Q) ≫
        (res).map ((inverseImageScalarProjection ev leg (projection hπ)).hom.app (op Q)) ≫
        (res).map (Leval k hT b) ≫ ((γ).hom.app (lambdaAction k).V).hom.app (op Q) =
      Feval k hT b ≫ ((Const).map (adjoint hπ)).hom.app (op Q) := by
  have : Etale leg := cmSchemeTower_map_etale_of_dominantCriterion D C P.preservation
    P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
    P.square P.universality dualityNaturality P.polarizationBaseChange compatibility
    h torsionFiniteEtale existence geometry hRigid
    DominantUnramifiedEtaleProof.dominantUnramifiedEtale q f.hom
  exact cmIntegralTraitTameLambdaGenericProjection_sectionEvaluation Kp hRep hEtale v
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hProper hdiv hℓ leg i
    (sourceLift k hT b) hπ

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
