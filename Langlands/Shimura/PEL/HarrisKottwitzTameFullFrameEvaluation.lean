import Langlands.Shimura.Coefficients.EtaleTwoStepScalarFrame
import Langlands.Shimura.PEL.HarrisKottwitzTameCoefficientNaturality

/-! # Evaluation of the full Harris generic comparison in a rational frame -/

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
local notation "m" => harrisCoefficientPrime ℓ.1
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ.1
local notation "R" => HarrisCoefficientIntegers K ℓ.1
local notation "coefficientDiagram" => cmHarrisCoefficientDiagram D ρ ℓ.1 (wide U) m hm
local notation "φ" => cmHarrisTameFullCoefficientGroupComparison Kp U ρ ℓ
local notation "covers" => cmIntegralTraitFullCoefficientCovers Kp hRep hEtale v.1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ
local notation "genericCovers" => cmHarrisCoefficientEtaleDiagram D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q (wide U)
  ρ ℓ.1 m hm existence geometry (hRigid (wide U))
local notation "genericMap" => cmIntegralTraitFullGenericCoverComparison Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ

local notation "rationalCover" k:arg => (genericCovers).action (op k)
local notation "rationalAction" k:arg => (coefficientDiagram).action (op k)
local notation "fullCover" k:arg => (covers).action (op k)
local notation "fullAction" k:arg => cmHarrisTameFullStageAction Kp U ρ ℓ k
local notation "genericAt" k:arg => cmIntegralTraitTameCoefficientGenericIso Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ k
local notation "deckMap" k:arg => ((φ).app (op k)).hom

open private genericRestrictionComparison_app rationalGroupComparison
  from Langlands.Shimura.PEL.HarrisKottwitzTameCoefficientNaturality

variable {Z : Scheme.{0}} (d : Z ⟶ (Y).left) (k : ℕ)
variable {Q : Z.Etale} (b : Q ⟶ (etaleObjectPullback d).obj (rationalCover k).V)

/-- The rational frame lift, viewed in the full cover pulled back along the composite
of the generic inclusion and the given map to the rational scheme. -/
def cmIntegralTraitFullGenericFrameLift :
    Q ⟶ (etaleObjectPullback (d ≫ j)).obj (fullCover k).V :=
  b ≫ (etaleObjectPullback d).map ((genericMap).hom.app (op k)) ≫
    (etaleObjectPullbackComp j d).inv.app (fullCover k).V

local notation "lift" => cmIntegralTraitFullGenericFrameLift Kp hRep hEtale v dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ d k b

/-- Evaluation after the full generic coefficient comparison is evaluation in the
corresponding lift of the twice-restricted integral full cover. -/
theorem cmIntegralTraitTameCoefficientGenericIso_sectionEvaluation :
    ((inverseImage d R).map (genericAt k).hom).hom.app (op Q) ≫
        inverseImageAssociatedSectionEvaluation d (rationalCover k) (rationalAction k) b =
      inverseImageTwoStepSectionEvaluation j (fullCover k) (fullAction k) d lift := by
  let T := rationalCover k
  let L := rationalAction k
  let e := deckMap k
  let S := (Action.res (Y).left.Etale e).obj T
  let a := (EquivariantDiagram.evaluation (op k)).map (genericMap)
  let M := (Action.res (ModuleCat.{0} R) e).obj L
  let N := rationalGroupComparison Kp (P := P) dualityNaturality existence geometry q hRigid U ρ ℓ
  let g := etaleCrossCoverMap (Y).left e (𝟙 S) (𝟙 M)
  have hgDef : N.hom.app (op k) = g := rfl
  let F := constantSheaf Z.smallEtaleTopology (ModuleCat.{0} R)
  have hId : (F.map (Action.Hom.hom (𝟙 M))).hom.app (op Q) =
      𝟙 ((F.obj M.V).obj.obj (op Q)) := by
    change (F.map (𝟙 M.V)).hom.app (op Q) = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  have hg : ((inverseImage d R).map g).hom.app (op Q) ≫
      inverseImageAssociatedSectionEvaluation d S M b =
    inverseImageAssociatedSectionEvaluation d T L b := by
    have hb : b ≫ (etaleObjectPullback d).map (𝟙 T.V) = b := by
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    have he := inverseImageCrossCoverMap_sectionEvaluation d e (𝟙 S) (𝟙 M) b
    change _ = inverseImageAssociatedSectionEvaluation d T L
      (b ≫ (etaleObjectPullback d).map (𝟙 T.V)) ≫ _ at he
    erw [hb, hId, Category.comp_id] at he
    exact he
  have hComparison : (genericAt k).hom ≫ g =
      (inverseImageConstantAssociatedMap j R (fullCover k)).app M ≫
        etaleCrossCoverMap (Y).left (MonoidHom.id _) a (𝟙 M) := by
    rw [← hgDef]
    exact (genericRestrictionComparison_app Kp hRep hEtale v dualityNaturality existence
      geometry hGen q hRigid U ρ ℓ (op k)).symm
  have hLift : lift ≫ etaleTorsorPullbackCompMap j d (fullCover k) =
      b ≫ (etaleObjectPullback d).map a.hom := by
    change (b ≫ _ ≫ (etaleObjectPullbackComp j d).inv.app (fullCover k).V) ≫
      (etaleObjectPullbackComp j d).hom.app (fullCover k).V = _
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rfl
  have hMap := congrArg (fun t => t.hom.app (op Q))
    ((inverseImage d R).map_comp (genericAt k).hom g)
  change ((inverseImage d R).map ((genericAt k).hom ≫ g)).hom.app (op Q) =
    ((inverseImage d R).map (genericAt k).hom).hom.app (op Q) ≫
      ((inverseImage d R).map g).hom.app (op Q) at hMap
  have he := inverseImageAssociatedSectionEvaluation_comp j d (fullCover k) M
    (MonoidHom.id _) a (𝟙 M) b lift hLift
  rw [hId, Category.comp_id] at he
  rw [← hg, ← Category.assoc, ← hMap]
  erw [hComparison]
  exact he

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
