import Langlands.Shimura.PEL.HarrisKottwitzTameCoefficientModelComparison
import Langlands.Shimura.PEL.HarrisKottwitzPointCountLambdaCoefficients
import Langlands.Shimura.PEL.HarrisKottwitzUniformizerCorrespondence

/-! # The uniformizer stages of the integral Harris coefficient model -/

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
local notation "𝔪" => IsLocalRing.maximalIdeal Oλ
local notation "ev" =>
  Pi.evalRingHom (fun l : FinitePlacesAbove K ℓ.1 => CoefficientIntegers l.1) lam
local notation "X" u:arg => ((cmIntegralTraitTower hRep (u).1).obj U).left
local notation "k+" i:arg => (Opposite.unop i + 1)
local notation "chosen" u:arg => cmIntegralTraitCoefficientModel ρ hRep hEtale u Kp dualityNaturality
  existence geometry hGen q hRigid ℓ U hProper hdiv hℓ
local notation "m" => harrisCoefficientPrime ℓ.1
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ.1
local notation "fullLevel" k:arg => cmHarrisTameCoefficientLevel Kp ρ ℓ U m hm k
local notation "fullIso" k:arg => cmIntegralTraitTameCoefficientModelIso Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ hProper hdiv hℓ k
local notation "fullTorsor" k:arg => cmIntegralTraitFullCoefficientTorsor Kp hRep hEtale v.1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ k
local notation "fullStage" k:arg => cmHarrisTameFullStageAction Kp U ρ ℓ k
local notation "assocFull" k:arg => etaleAssociatedFunctor (X v) (fullTorsor k)
local notation "Eλ" => sheafExtendScalars ev (X v)
local notation "Mλ" => cmHarrisTameLambdaLatticeAction Kp U ρ ℓ lam
local notation "localModule" k:arg => (congruenceCoefficientDiagram 𝔪 Mλ).action (op k)
local notation "localCovers" u:arg => cmIntegralTraitLambdaCovers Kp hRep hEtale (u).1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam
local notation "localTorsor" u:arg k:arg => (localCovers u).action (op k)
local notation "localSheaf" u:arg k:arg =>
  (etaleAssociatedFunctor (X u) (localTorsor u k)).obj (localModule k)
local notation "crossIso" k:arg => cmIntegralTraitTameLambdaStageCrossCoverIso Kp hRep hEtale v.1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam k

private local instance (k : ℕ) :
    ((fullLevel k).obj.subgroup.subgroupOf U.obj.subgroup).Normal :=
  cmHarrisTameCoefficientLevel_normal Kp ρ ℓ U m hm k

private def chosenProjectedCokernelIso (π : Oλ) (k : ℕ) :
    cokernel (π ^ k • 𝟙 ((Eλ).obj ((chosen v).coefficients.obj (op k)))) ≅
      cokernel (π ^ k • 𝟙 ((Eλ).obj ((assocFull k).obj (fullStage k)))) := by
  let e := (Eλ).mapIso (fullIso k)
  exact cokernel.mapIso _ _ e e (by
    simp only [Linear.smul_comp, Linear.comp_smul, Category.comp_id, Category.id_comp])

/-- The positive uniformizer stage of the chosen model is the associated
coefficient sheaf on the integral single-place cover. -/
def cmIntegralTraitTameLambdaModelIso {π : Oλ} (hπ : Irreducible π) (i : ℕᵒᵖ) :
    (cmHarrisUniformizerReduction lam π (chosen v).coefficients).obj i ≅
      (localSheaf v (k+ i)) :=
  chosenProjectedCokernelIso Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid
    U ρ ℓ lam hProper hdiv hℓ π (k+ i) ≪≫
  cmIntegralTraitTameLambdaStageSheafIso Kp hRep hEtale v.1
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hπ (k+ i)

/-- On the full tame cover the comparison carries the uniformizer projection
to the single-place lattice projection. -/
@[reassoc] theorem cmIntegralTraitTameLambdaModelIso_projection {π : Oλ}
    (hπ : Irreducible π) (i : ℕᵒᵖ) :
    cmHarrisUniformizerProjection lam π (chosen v).coefficients i ≫
        (cmIntegralTraitTameLambdaModelIso Kp hRep hEtale v dualityNaturality existence geometry
          hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ i).hom ≫ (crossIso (k+ i)).hom =
      (Eλ).map (fullIso (k+ i)).hom ≫
        (constantAssociatedExtendScalarsComparison ev (X v) (fullTorsor (k+ i))).app
          (fullStage (k+ i)) ≫
        (assocFull (k+ i)).map (cmHarrisTameLambdaStageQuotient Kp U ρ ℓ lam hπ (k+ i)) := by
  let k := k+ i
  let e := chosenProjectedCokernelIso Kp hRep hEtale v dualityNaturality existence geometry
    hGen q hRigid U ρ ℓ lam hProper hdiv hℓ π k
  let c := cmIntegralTraitTameLambdaStageSheafIso Kp hRep hEtale v.1
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hπ k
  let d := crossIso k
  have he : cokernel.π _ ≫ e.hom = (Eλ).map (fullIso k).hom ≫ cokernel.π _ :=
    cokernel.π_desc _ _ _
  have hc := cmIntegralTraitTameLambdaStageSheafIso_projection Kp hRep hEtale v.1
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hπ k
  change cokernel.π _ ≫ (e.hom ≫ c.hom) ≫ d.hom = _
  simp only [Category.assoc, reassoc_of% he]
  exact congrArg (fun f => (Eλ).map (fullIso k).hom ≫ f) hc

local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
local notation "pointCoeff" => cmHarrisPointCountLambdaCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam v
local notation "baseChange" =>
  ((cmConjugatePlaceModelIso E v).app (cmIntegralRepresentation hRep U).scheme.obj).inv

/-- The point-count coefficient stage is obtained from the positive uniformizer
stage by the conjugate-place comparison of trait models. -/
def cmHarrisPointCountLambdaModelIso {π : Oλ} (hπ : Irreducible π) (i : ℕᵒᵖ) :
    (inverseImage baseChange Oλ).obj ((cmHarrisUniformizerReduction lam π
      (chosen w).coefficients).obj i) ≅ (pointCoeff).coefficients.obj i := by
  let k := k+ i
  let hCover := cmIntegralTraitLambdaCovers_isFiniteGeometricTorsor Kp hRep hEtale (w).1
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam (op k)
  exact (inverseImage baseChange Oλ).mapIso
    (cmIntegralTraitTameLambdaModelIso Kp hRep hEtale w dualityNaturality existence geometry
      hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ i) ≪≫
    (inverseImageConstantAssociatedIso baseChange Oλ (localTorsor w k) hCover).app (localModule k)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
