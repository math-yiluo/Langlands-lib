import Langlands.Shimura.Coefficients.EtaleScalarProjectionPasting
import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaModelComparison

/-! # The single-place scalar projection on the generic Harris scheme -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open ModuleCat NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Cohomology
open Langlands.Geometry.EtaleInverseImage Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.Geometry Langlands.Geometry.EtaleCohomologyAction
open Langlands.Geometry.EtaleDerivedSections
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped Pointwise

set_option autoImplicit false
set_option hygiene false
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

private local instance : v.1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := v.2

local notation "wide" V:arg => Kp.smallProductLevelFunctor.obj V
local notation "models" => cmIntegralTraitTower hRep v.1
local notation "X" => ((models).obj U).left
local notation "j" => cmIntegralTraitGenericInclusion hRep v.1 Kp dualityNaturality
  existence geometry hGen q U
local notation "rationalModels" => representedCMOverTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  (chosenCMLevelRepresentation D C P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability P.square P.universality dualityNaturality
    P.polarizationBaseChange compatibility h torsionFiniteEtale q)
local notation "Y" => (rationalModels).obj (wide U)
local notation "R" => HarrisCoefficientIntegers K ℓ.1

variable (lam : FinitePlacesAbove K ℓ.1)
variable (hProper : IntegralDivisionProperStatement Dat P hAway compatibility)
variable (hdiv : D.IsDivision) (hℓ : ℓ.1 ≠ rationalPrimePlace p)

private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "Oλ" => CoefficientIntegers lam.1
local notation "𝔪" => IsLocalRing.maximalIdeal Oλ
local notation "ev" =>
  Pi.evalRingHom (fun l : FinitePlacesAbove K ℓ.1 => CoefficientIntegers l.1) lam
local notation "m" => harrisCoefficientPrime ℓ.1
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ.1
local notation "fullLevel" k:arg => cmHarrisTameCoefficientLevel Kp ρ ℓ U m hm k

private local instance (k : ℕ) :
    ((fullLevel k).obj.subgroup.subgroupOf U.obj.subgroup).Normal :=
  cmHarrisTameCoefficientLevel_normal Kp ρ ℓ U m hm k

local notation "system" => cmHarrisCoefficientSystem D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q (wide U)
  ρ ℓ.1 m hm existence geometry (hRigid (wide U))
local notation "k+" i:arg => ((i).unop + 1)
local notation "E[" S "]" => sheafExtendScalars ev S
local notation "I[" f "]" => inverseImage f R
local notation "P[" f "]" => inverseImageScalarProjection ev f
local notation "chosen" => cmIntegralTraitCoefficientModel ρ hRep hEtale v Kp dualityNaturality
  existence geometry hGen q hRigid ℓ U hProper hdiv hℓ
local notation "fullIso" k:arg => cmIntegralTraitTameCoefficientModelIso Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ hProper hdiv hℓ k
local notation "genericAt" k:arg => cmIntegralTraitTameCoefficientGenericIso Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ k
local notation "fullCover" k:arg => cmIntegralTraitFullCoefficientTorsor Kp hRep hEtale v.1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ k
local notation "fullAction" k:arg => cmHarrisTameFullStageAction Kp U ρ ℓ k
local notation "fullSheaf" k:arg => (etaleAssociatedFunctor X (fullCover k)).obj (fullAction k)
local notation "lambdaCover" k:arg =>
  (cmIntegralTraitLambdaCovers Kp hRep hEtale v.1 dualityNaturality existence geometry hGen q
    hRigid U ρ ℓ lam).action (op k)
local notation "lambdaAction" k:arg =>
  (congruenceCoefficientDiagram 𝔪 (cmHarrisTameLambdaLatticeAction Kp U ρ ℓ lam)).action (op k)
local notation "lambdaSheaf" k:arg => (etaleAssociatedFunctor X (lambdaCover k)).obj (lambdaAction k)
local notation "lambdaIso" hπ:max i:max => cmIntegralTraitTameLambdaModelIso Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ i
local notation "crossIso" k:arg => cmIntegralTraitTameLambdaStageCrossCoverIso Kp hRep hEtale v.1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam k
local notation "qChosen" hπ:max i:max =>
  cmHarrisUniformizerProjection lam _ (chosen).coefficients i ≫ (lambdaIso hπ i).hom
local notation "chosenGen" k:arg => (chosen).genericComparison.app (op k)

/-- The uniformizer quotient of the scalar extension of the explicit integral full sheaf,
identified with the single-place associated sheaf. -/
def cmIntegralTraitTameLambdaExplicitProjection {π : Oλ} (hπ : Irreducible π) (k : ℕ) :
    E[X].obj (fullSheaf k) ⟶ lambdaSheaf k :=
  cokernel.π _ ≫ (cmIntegralTraitTameLambdaStageSheafIso Kp hRep hEtale v.1
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hπ k).hom

local notation "qFull" hπ:max k:max => cmIntegralTraitTameLambdaExplicitProjection Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hπ k

/-- The projection on the chosen model is the projection on the explicit full cover
under the comparison of models. -/
@[reassoc] theorem cmIntegralTraitTameLambdaModelIso_projection_eq {π : Oλ}
    (hπ : Irreducible π) (i : ℕᵒᵖ) :
    qChosen hπ i = E[X].map (fullIso (k+ i)).hom ≫ qFull hπ (k+ i) := by
  let k := k+ i
  let e := crossIso k
  have hc := cmIntegralTraitTameLambdaModelIso_projection Kp hRep hEtale v dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ i
  have hq := cmIntegralTraitTameLambdaStageSheafIso_projection Kp hRep hEtale v.1
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hπ k
  change qFull hπ k ≫ e.hom = _ at hq
  apply (cancel_mono e.hom).1
  simp only [Category.assoc]
  erw [hq]
  exact hc

/-- Specializing the scalar-extended rational stage on the trait and taking its
positive uniformizer quotient gives the generic single-place associated sheaf. -/
def cmIntegralTraitTameLambdaGenericProjection {π : Oλ} (hπ : Irreducible π) (i : ℕᵒᵖ) :
    E[(Y).left].obj ((system).obj (op (k+ i))) ⟶ (inverseImage j Oλ).obj (lambdaSheaf (k+ i)) :=
  E[(Y).left].map (chosenGen (k+ i)).inv ≫ P[j] (qChosen hπ i)

local notation "projection" hπ:max i:max => cmIntegralTraitTameLambdaGenericProjection Kp hRep
  hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ i

/-- Precomposing with the full generic coefficient comparison gives the restriction
of the projection on the explicit integral full cover. -/
@[reassoc] theorem cmIntegralTraitTameLambdaGenericProjection_precomp {π : Oλ}
    (hπ : Irreducible π) (i : ℕᵒᵖ) :
    E[(Y).left].map (genericAt (k+ i)).hom ≫ projection hπ i = P[j] (qFull hπ (k+ i)) := by
  let k := k+ i
  have hg := cmIntegralTraitTameCoefficientModelIso_generic Kp hRep hEtale v
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ hProper hdiv hℓ k
  have hInv : (genericAt k).hom ≫ (chosenGen k).inv ≫ I[j].map (fullIso k).hom = 𝟙 _ := by
    apply (cancel_epi (I[j].map (fullIso k).hom)).1
    rw [← Category.assoc, ← Category.assoc, hg, Iso.hom_inv_id, Category.id_comp,
      Category.comp_id]
  unfold cmIntegralTraitTameLambdaGenericProjection
  rw [cmIntegralTraitTameLambdaModelIso_projection_eq, inverseImageScalarProjection_precomp]
  calc
    _ = E[(Y).left].map
          ((genericAt k).hom ≫ (chosenGen k).inv ≫ I[j].map (fullIso k).hom) ≫ P[j] (qFull hπ k) := by
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        rfl
    _ = _ := by rw [hInv, CategoryTheory.Functor.map_id, Category.id_comp]

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
