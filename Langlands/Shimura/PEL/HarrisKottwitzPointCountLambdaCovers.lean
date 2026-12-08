import Langlands.Shimura.Coefficients.CongruenceDiagram
import Langlands.Shimura.Coefficients.EtaleTorsorPullback
import Langlands.Shimura.PEL.HarrisKottwitzConjugatePlaceTrait
import Langlands.Shimura.PEL.HarrisKottwitzIntegralTraitLambdaCovers
import Langlands.Shimura.PEL.HarrisTaylorCMGeometricGaloisDerivedShiftMaps

/-! # Single-place coefficient covers on the point-count trait -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.Global.AdelicFunctoriality Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients Langlands.GaloisRepresentation
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.KottwitzUnramified
open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite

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
variable {p : ℕ} [Fact p.Prime]
variable {Dat : HarrisKottwitzPrimeLocalDatum D C p}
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
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (U : SmallTameLevel D p)
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1)

variable (v : FinitePlacesAbove F (rationalPrimePlace p))

private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
private local instance : (w).1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := (w).2
local notation "shift" => cmGeometricExponentShift 1
local notation "Oλ" => CoefficientIntegers lam.1
local notation "𝔪" => IsLocalRing.maximalIdeal Oλ
local notation "M" => cmHarrisTameLambdaLatticeAction Kp U ρ ℓ lam
local notation "groups" => shift ⋙ torsionCongruenceGroups 𝔪 M
local notation "levels" => cmHarrisTameLambdaLevels Kp U ρ ℓ lam
local notation "level" r:arg => cmHarrisTameLambdaLevel Kp U ρ ℓ lam (Opposite.unop r + 1)
local notation "levelLe" r:arg => cmHarrisTameLambdaLevel_le Kp U ρ ℓ lam (Opposite.unop r + 1)
local notation "repr" V:arg => cmIntegralRepresentation hRep V
local notation "rational" => cmIntegralTraitTower hRep (w).1
local notation "direct" => cmIntegralBaseTower hRep ⋙ ObjectProperty.ι _ ⋙ Over.pullback (traitToPrimeLocal v)
local notation "comparison" V:arg => (cmConjugatePlaceModelIso E v).app (repr V).scheme.obj
local notation "conjugateBase" => ((rational).obj U).left
local notation "pointBase" => (traitModel v (repr U).scheme).left
local notation "baseChange" => (comparison U).inv

/-- The starting diagram over the conjugate model, indexed by positive powers. -/
private def shiftedCovers : EquivariantDiagram groups (conjugateBase).Etale :=
  EquivariantDiagram.reindex shift (cmIntegralTraitLambdaCovers Kp hRep
    hEtale (w).1 dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam)

local notation "source" => shiftedCovers Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam v

/-- The quotient actions on the coefficient modules, indexed by positive powers. -/
def cmHarrisPointCountLambdaModules : EquivariantDiagram groups (ModuleCat.{0} Oλ) :=
  EquivariantDiagram.reindex shift (congruenceCoefficientDiagram 𝔪 M)

/-- The single-place coefficient covers at exponent `r+1`, base changed to the
point-count model using the comparison of the two trait conventions. -/
def cmHarrisPointCountLambdaCovers : EquivariantDiagram groups (pointBase).Etale :=
  (etaleTorsorDiagramPullback (X := conjugateBase) (Z := pointBase) baseChange groups).obj source

local notation "covers" => cmHarrisPointCountLambdaCovers Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam v
local notation "projection" r:arg => pullback.fst ((source).obj.obj r).hom baseChange

/-- Each cover of the point-count model carries its finite geometric torsor action. -/
theorem cmHarrisPointCountLambdaCovers_isFiniteGeometricTorsor (r : ℕᵒᵖ) :
    IsFiniteGeometricTorsor pointBase ((covers).action r) :=
  etaleTorsorDiagramPullback_isFiniteGeometricTorsor (X := conjugateBase) (Z := pointBase) baseChange groups source
    (fun s => cmIntegralTraitLambdaCovers_isFiniteGeometricTorsor Kp hRep hEtale (w).1
      dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam ((shift).obj s)) r

/-- The covering scheme is the point-count trait model at the refined tame level. -/
def cmHarrisPointCountLambdaCoverModelIso (r : ℕᵒᵖ) :
    ((covers).obj.obj r).left ≅ (traitModel v (repr (level r)).scheme).left :=
  asIso (projection r) ≪≫ comparison (level r)

local notation "coverModel" r:arg => cmHarrisPointCountLambdaCoverModelIso Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam v r

omit [IsCMField F] [Module.Finite ℚ A] in
private theorem comparison_naturality {V W : SmallTameLevel D p} (a : V ⟶ W) :
    ((rational).map a).left ≫ (comparison W).hom =
      (comparison V).hom ≫ ((direct).map a).left :=
  (cmConjugatePlaceModelIso E v).hom.naturality ((cmIntegralBaseTower hRep).map a).hom

/-- Under the model comparison, the cover projection is the represented tame-level inclusion. -/
theorem cmHarrisPointCountLambdaCoverModelIso_over (r : ℕᵒᵖ) :
    (coverModel r).hom ≫ (traitLevelMap v ((repr (level r)).levelMap
      (inclusion (levelLe r)) (repr U))).left = ((covers).obj.obj r).hom := by
  let a : level r ⟶ U := cmSmallTameInclusion (levelLe r)
  change (projection r ≫ (comparison (level r)).hom) ≫ ((direct).map a).left =
    pullback.snd ((source).obj.obj r).hom baseChange
  rw [Category.assoc, ← comparison_naturality (hRep := hRep) (v := v) a, ← Category.assoc]
  change (projection r ≫ ((source).obj.obj r).hom) ≫ (comparison U).hom = _
  rw [pullback.condition, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Under the model comparison, the action of a quotient class is represented by
inverse translation by any tame representative. -/
theorem cmHarrisPointCountLambdaCoverModelIso_deck (r : ℕᵒᵖ) (g : U.obj.subgroup) :
    ((covers).ρ r (QuotientGroup.mk g)).asHom.left ≫ (coverModel r).hom =
      (coverModel r).hom ≫ (traitLevelMap v ((repr (level r)).levelMap
        (normalInverseArrow U.obj (level r).obj (levelLe r) g) (repr (level r)))).left := by
  let a : level r ⟶ level r := ObjectProperty.homMk
    (normalInverseArrow U.obj (level r).obj (levelLe r) g)
  let action := (etaleTorsorPullbackFunctor baseChange ((groups).obj r)).obj ((source).action r)
  change (action.ρ (QuotientGroup.mk g)).asHom.left ≫
      (projection r ≫ (comparison (level r)).hom) =
      (projection r ≫ (comparison (level r)).hom) ≫ ((direct).map a).left
  have hp : (action.ρ (QuotientGroup.mk g)).asHom.left ≫ projection r =
      projection r ≫ ((source).ρ r (QuotientGroup.mk g)).asHom.left :=
    etaleTorsorPullbackFunctor_ρ_fst baseChange ((source).action r) (QuotientGroup.mk g)
  rw [← Category.assoc, hp, Category.assoc, Category.assoc,
    ← comparison_naturality (hRep := hRep) (v := v) a]
  have h := cmIntegralTraitLambdaCovers_ρ_mk Kp hRep hEtale (w).1 dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam ((shift).obj r) g
  exact congrArg (fun k => projection r ≫ k ≫ (comparison (level r)).hom) h

/-- Under the model comparison, the transition is the represented forgetting map. -/
theorem cmHarrisPointCountLambdaCoverModelIso_transition {i j : ℕᵒᵖ} (f : i ⟶ j) :
    ((covers).obj.map f).left ≫ (coverModel j).hom =
      (coverModel i).hom ≫ (traitLevelMap v ((repr (level i)).levelMap
        ((levels).map ((shift).map f)).hom (repr (level j)))).left := by
  let a : level i ⟶ level j := (levels).map ((shift).map f)
  change ((etaleObjectPullback baseChange).map ((source).obj.map f)).left ≫
      (projection j ≫ (comparison (level j)).hom) =
    (projection i ≫ (comparison (level i)).hom) ≫ ((direct).map a).left
  have hp : ((etaleObjectPullback baseChange).map ((source).obj.map f)).left ≫ projection j =
    projection i ≫ ((source).obj.map f).left := pullback.lift_fst _ _ _
  rw [← Category.assoc, hp, Category.assoc, Category.assoc,
    ← comparison_naturality (hRep := hRep) (v := v) a]
  rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
