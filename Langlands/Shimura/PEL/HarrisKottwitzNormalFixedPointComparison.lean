import Langlands.Shimura.PEL.HarrisKottwitzNormalLambdaModelComparison
import Langlands.Shimura.PEL.HarrisKottwitzPlaceFixedPointTransport
import Langlands.Shimura.PEL.HarrisKottwitzPointCountFixedPointComparison

/-! # Weighted fixed-point sums on the conjugate trait -/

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

open Langlands.Geometry.EtaleDerivedSections
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

variable (g : TameGroup D p)
variable (hProper : IntegralDivisionProperStatement Dat P hAway compatibility)
variable (hdiv : D.IsDivision) (hℓ : ℓ.1 ≠ rationalPrimePlace p)

local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
private local instance : (w).1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := (w).2
private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "wide" U:arg => Kp.smallProductLevelFunctor.obj U
local notation "V" => cmSmallTameHeckeRefinement U g

local notation "normalLeft" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le_base U g)
local notation "incl" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le U g)
local notation "forget" => cmSmallTameHeckeLeft U g
local notation "translate" => cmSmallTameHeckeRight U g
local notation "normalRight" => incl ≫ translate
local notation "hVU" => smallProductLevel_le Kp (cmSmallTameHeckeRefinement_le_base U g)
local notation "inclusion" => smallCMInclusion D hVU
local notation "schemes" => cmSchemeTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q
local notation "models" => cmIntegralTraitTower hRep (w).1
local notation "M" B:arg => cmIntegralTraitCoefficientModel ρ hRep hEtale (w) Kp
  dualityNaturality existence geometry hGen q hRigid ℓ B hProper hdiv hℓ
local notation "forgetModel" => ((models).map (normalLeft)).left
local notation "translateModel" => ((models).map (normalRight)).left
local notation "genericInclusion" B:arg => cmIntegralTraitGenericInclusion hRep (w).1 Kp
  dualityNaturality existence geometry hGen q B
local notation "Oλ" => CoefficientIntegers lam.1
local notation "m" => harrisCoefficientPrime ℓ.1
local notation "hecke" => cmHarrisPointCountHeckeCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "a" => (CompletionPadic.residuePrime ℓ.1 ^ (hecke).scaleExponent)

variable (e : ℕ) (he : CMHarrisLatticeScaled D ρ ℓ.1 (inclusion) e)
variable {s t : ℕ}
variable (f : (⟨Kp.smallProductLevelFunctor.obj V, s⟩ : CMScaledLevel D ρ ℓ.1) ⟶
  ⟨Kp.smallProductLevelFunctor.obj U, t⟩)
variable (hf : f.hom = Kp.smallProductLevelFunctor.map (normalRight))

local notation "forgetGen" => (schemes).map (inclusion)
local notation "translateGen" => (schemes).map f.hom
local notation "β" => (m ^ e * m ^ (t - s))

private theorem normalForgetSquare :
    genericInclusion V ≫ forgetModel = forgetGen ≫ genericInclusion U := by
  have hs := cmIntegralTraitGenericInclusion_naturality hRep (w).1 Kp dualityNaturality
    existence geometry hGen q (normalLeft)
  change genericInclusion V ≫ forgetModel =
    (schemes).map (Kp.smallProductLevelFunctor.map (normalLeft)) ≫ genericInclusion U at hs
  rwa [cmSmallTameInclusion_product] at hs

include hf in
private theorem normalTranslateSquare :
    genericInclusion V ≫ translateModel = translateGen ≫ genericInclusion U := by
  rw [hf]
  exact cmIntegralTraitGenericInclusion_naturality hRep (w).1 Kp dualityNaturality
    existence geometry hGen q (normalRight)

local notation "ha" => normalForgetSquare Kp hRep v dualityNaturality existence geometry hGen q U g
local notation "hb" => normalTranslateSquare Kp hRep v dualityNaturality existence geometry hGen q U ρ ℓ g f hf
local notation "normalModel" =>
  cmHarrisNormalLefschetzModelCoefficient D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality dualityNaturality
    P.polarizationBaseChange compatibility h torsionFiniteEtale q (w).1 ρ ℓ.1 existence geometry
    hRigid (wide U) (wide V) hVU e he (M U) (M V) forgetModel (ha) f translateModel (hb)
local notation "pointModel" => cmHarrisPointCountHeckeConjugateRefinementCoefficient Kp hRep
  hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g
local notation "η" hπ:max => cmIntegralTraitTameLambdaSystemIso Kp hRep hEtale (w)
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ
local notation "reduce" π:max => cmHarrisUniformizerCorrespondenceCoefficient lam π
  forgetModel translateModel (normalModel)

local notation "normalRefinement" => cmHarrisPointCountHeckeConjugateTraitRefinement Kp hRep
  hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g
local notation "κ" => cmHarrisPointCountConjugateLambdaSystemIso Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam
local notation "fU" => ((models).obj U).hom
local notation "fV" => ((models).obj V).hom
local notation "ha₀" => Over.w ((models).map (normalLeft))
local notation "hb₀" => Over.w ((models).map (normalRight))
local notation "Λ" => FiniteCompletion K lam.1
local notation "sum" => placeModelFixedPointSum (w).1 fU fV forgetModel translateModel ha₀ hb₀ Λ
local notation "geoA" => placeGeometricSpecialFibreMap (w).1 fU fV forgetModel ha₀
local notation "geoB" => placeGeometricSpecialFibreMap (w).1 fU fV translateModel hb₀
local notation "transportSum" => placeModelFixedPointSum_transportCorrespondenceCoefficient
  (w).1 Λ fU fV forgetModel translateModel ha₀ hb₀
local notation "scaleSum" => placeModelFixedPointSum_nsmul (w).1 Λ fU fV
  forgetModel translateModel ha₀ hb₀

/-- The uniformizer reduction of the normal Lefschetz coefficient before transport
onto the single-place associated system. -/
def cmHarrisReducedNormalLefschetzCoefficient (π : Oλ) := reduce π

local notation "reducedNormal" π:max => cmHarrisReducedNormalLefschetzCoefficient Kp hRep hEtale
  v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g hProper hdiv hℓ e he f hf π

/-- On the conjugate trait, the scaled normal model sum equals the weighted
point-count sum for the normal refinement. -/
theorem cmHarrisNormalLefschetzModelFixedPointSum_eq {π : Oλ} (hπ : Irreducible π) (j : ℕ)
    [Finite (fixedPoints (placeGeometricSpecialToResidueClosure (w).1 fU) geoA geoB
      (placeGeometricSpecialFrobenius (w).1 fU j))] :
    a • sum (reducedNormal π) j = β • sum (normalRefinement) j := by
  let u := cmHarrisNormalLefschetzLambdaModelCoefficient Kp hRep hEtale v dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam g hProper hdiv hℓ e he f hf hπ
  have hCoeff : a • u = β • pointModel := by
    refine NatTrans.ext (funext fun r => ?_)
    simpa only [NatTrans.app_nsmul] using
      cmHarrisNormalLefschetzLambdaModelCoefficient_eq Kp hRep hEtale v dualityNaturality
        existence geometry hGen q hRigid U ρ ℓ lam g r hProper hdiv hℓ e he f hf hπ
  calc
    a • sum (reducedNormal π) j = a • sum u j :=
      congrArg (a • ·) (transportSum (η hπ) (reducedNormal π) j).symm
    _ = sum (a • u) j := (scaleSum u j a).symm
    _ = sum (β • pointModel) j := congrArg (fun c => sum c j) hCoeff
    _ = β • sum pointModel j := scaleSum pointModel j β
    _ = β • sum (normalRefinement) j := congrArg (β • ·) (transportSum κ (normalRefinement) j)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
