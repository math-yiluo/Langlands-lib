import Langlands.Geometry.EtaleCorrespondenceCoefficientTransport
import Langlands.Shimura.PEL.HarrisKottwitzNormalPointCountFrames
import Langlands.Shimura.PEL.HarrisKottwitzPointCountLambdaNaturality
import Langlands.Shimura.PEL.HarrisKottwitzConjugatePlaceFixedPointSum
import Langlands.Shimura.PEL.HarrisKottwitzTameHeckeFixedPointSum

/-! # Integral and generic Hecke coefficients on the conjugate trait -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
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

variable (g : TameGroup D p) (r : ℕᵒᵖ)

local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
private local instance : (w).1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := (w).2
private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "wide" B:arg => Kp.smallProductLevelFunctor.obj B
local notation "Z" => cmSmallTameHeckeLevel U g
local notation "V" => cmSmallTameHeckeRefinement U g
local notation "incl" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le U g)
local notation "forget" => cmSmallTameHeckeLeft U g
local notation "translate" => cmSmallTameHeckeRight U g
local notation "normalLeft" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le_base U g)
local notation "normalRight" => incl ≫ translate
local notation "schemes" => cmSchemeTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q
local notation "genLeg" a:arg => (schemes).map (Kp.smallProductLevelFunctor.map (incl ≫ a))
local notation "models" => cmIntegralTraitTower hRep (w).1
local notation "pointModels" => cmHarrisPointCountTraitTower hRep v
local notation "modelLeg" a:arg => ((models).map a).left
local notation "pointLeg" a:arg => ((pointModels).map a).left
local notation "modelIso" B:arg =>
  (cmConjugatePlaceModelIso E v).app (cmIntegralRepresentation hRep B).scheme.obj
local notation "j" B:arg => cmIntegralTraitGenericInclusion hRep (w).1 Kp
  dualityNaturality existence geometry hGen q B
local notation "J" B:arg => cmHarrisPointCountGenericInclusion Kp hRep v
  dualityNaturality existence geometry hGen q B
local notation "Oλ" => CoefficientIntegers lam.1
local notation "I[" f "]" => inverseImage f Oλ
local notation "shift" => cmGeometricExponentShift 1
local notation "λCovers" => EquivariantDiagram.reindex shift
  (cmIntegralTraitLambdaCovers Kp hRep hEtale (w).1 dualityNaturality existence geometry
    hGen q hRigid U ρ ℓ lam)
local notation "hSource" => fun i => cmIntegralTraitLambdaCovers_isFiniteGeometricTorsor Kp hRep
  hEtale (w).1 dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam ((shift).obj i)
local notation "λSystem" => cmIntegralTraitTameLambdaSystem Kp hRep hEtale (w)
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam
local notation "pointCoefficients" => cmHarrisPointCountLambdaCoefficients Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam v
local notation "pointSystem" => (pointCoefficients).coefficients
local notation "pointModule" => (pointCoefficients).modules.action r
local notation "hecke" => cmHarrisPointCountHeckeCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "pointCoefficient" => cmHarrisPointCountHeckeGenericCoefficient Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g
local notation "conjugateCoefficient" => cmHarrisPointCountHeckeConjugateGenericCoefficient
  Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r
local notation "λToPoint" =>
  (etaleAssociatedVaryingSystemInverseImage (modelIso U).inv Oλ (λCovers) (hSource)).app
    (cmHarrisPointCountLambdaModules Kp U ρ ℓ lam)

/-- On the conjugate trait the pullback of the point-count system identifies
with the associated system of the single-place coefficient covers. -/
def cmHarrisPointCountConjugateLambdaSystemIso :
    pointSystem ⋙ I[(modelIso U).hom] ≅ λSystem :=
  correspondenceInverseImageIsoCancel (modelIso U) (λToPoint)

local notation "η" => cmHarrisPointCountConjugateLambdaSystemIso Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam

/-- The point-count coefficient transported to the conjugate trait and
refined to the normal tame level, before identifying the coefficient systems. -/
def cmHarrisPointCountHeckeConjugateTraitRefinement :=
  cmIntegralTameHeckeRefinementCoefficient hRep (w).1 U g
    (cmConjugatePlaceTraitCoefficient E v ((cmIntegralBaseTower hRep).map forget).hom
      ((cmIntegralBaseTower hRep).map translate).hom (hecke).coefficientMap)

local notation "traitRefinement" => cmHarrisPointCountHeckeConjugateTraitRefinement Kp hRep
  hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g

/-- The same coefficient on the explicit single-place system at the conjugate place. -/
def cmHarrisPointCountHeckeConjugateRefinementCoefficient :
    λSystem ⋙ I[modelLeg (normalRight)] ⟶ λSystem ⋙ I[modelLeg (normalLeft)] :=
  transportCorrespondenceCoefficient (η) (traitRefinement)

local notation "refinementCoefficient" => cmHarrisPointCountHeckeConjugateRefinementCoefficient
  Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g

omit [IsCMField F] [Module.Finite ℚ A] in
private theorem conjugate_model_square {B B' : SmallTameLevel D p} (a : B ⟶ B') :
    modelLeg a ≫ (modelIso B').hom = (modelIso B).hom ≫ pointLeg a :=
  (cmConjugatePlaceModelIso E v).hom.naturality ((cmIntegralBaseTower hRep).map a).hom

private theorem trait_generic_square (a : Z ⟶ U) :
    genLeg a ≫ j U = (j V ≫ modelLeg (incl)) ≫ modelLeg a := by
  rw [Category.assoc, ← Over.comp_left, ← Functor.map_comp]
  exact (cmIntegralTraitGenericInclusion_naturality hRep (w).1 Kp
    dualityNaturality existence geometry hGen q (incl ≫ a)).symm

private theorem point_generic_square (a : Z ⟶ U) :
    genLeg a ≫ J U = (J V ≫ pointLeg (incl)) ≫ pointLeg a := by
  rw [Category.assoc, ← Over.comp_left, ← Functor.map_comp]
  exact (cmHarrisPointCountGenericInclusion_naturality Kp hRep v
    dualityNaturality existence geometry hGen q (incl ≫ a)).symm

omit [IsCMField F] in
private theorem right_refinement_leg :
    modelLeg (incl) ≫ modelLeg translate = modelLeg (normalRight) := by
  rw [Functor.map_comp, Over.comp_left]

local notation "modelSq" => conjugate_model_square hRep v
local notation "traitSq" => trait_generic_square Kp hRep v dualityNaturality
  existence geometry hGen q U g
local notation "pointSq" => point_generic_square Kp hRep v dualityNaturality
  existence geometry hGen q U g
local notation "rightEq" => right_refinement_leg hRep v U g
local notation "leftEq" => cmIntegralTameHeckeRefinement_left hRep (w).1 U g

private theorem generic_trait_pasting
    (ha : genLeg forget ≫ j U = j V ≫ modelLeg (normalLeft))
    (hb : genLeg translate ≫ j U = j V ≫ modelLeg (normalRight)) :
    Functor.whiskerRight (correspondenceProjectionIso pointSystem
        (rfl : j U ≫ (modelIso U).hom = J U)).hom I[genLeg translate] ≫ (pointCoefficient) =
      correspondenceCoefficient ha hb (traitRefinement) ≫
        Functor.whiskerRight (correspondenceProjectionIso pointSystem
          (rfl : j U ≫ (modelIso U).hom = J U)).hom I[genLeg forget] := by
  have hq : (j V ≫ modelLeg (incl)) ≫ (modelIso Z).hom = J V ≫ pointLeg (incl) := by
    rw [Category.assoc, modelSq (incl), ← Category.assoc]
    rfl
  let c := (hecke).coefficientMap
  let d := correspondenceCoefficient (modelSq forget) (modelSq translate) c
  have hp := correspondenceCoefficient_paste_projection pointSystem
    (rfl : j U ≫ (modelIso U).hom = J U) hq (modelSq forget) (modelSq translate)
    (traitSq forget) (traitSq translate) (pointSq forget) (pointSq translate) c
  have href : correspondenceCoefficient ha hb (traitRefinement) =
      correspondenceCoefficient (traitSq forget) (traitSq translate) d := by
    exact correspondenceCoefficient_refined_composite_of_legs (leftEq) (rightEq)
      ha hb (traitSq forget) (traitSq translate) d
  rw [href]
  exact hp

local notation "compare" => associatedInverseImageProjectionComparison (modelIso U).inv (J U)
  (cmHarrisPointCountGenericInclusion_comp_comparison_inv Kp hRep v
    dualityNaturality existence geometry hGen q U) ((λCovers).action r) (pointModule)

private theorem generic_coefficients_comparison :
    I[j U].map ((η).hom.app r) ≫ (compare) =
      (projectionInverseImageIso Oλ (modelIso U).hom (J U) (j U) rfl).hom.app
        ((pointSystem).obj r) := by
  rw [cmHarrisPointCountConjugateLambdaSystemIso, correspondenceInverseImageIsoCancel_hom_app]
  exact inverseImageIsoCancel_projection (modelIso U) (j U) rfl
    (cmHarrisPointCountGenericInclusion_comp_comparison_inv Kp hRep v
      dualityNaturality existence geometry hGen q U) ((λToPoint).app r)

set_option maxHeartbeats 2800000 in
private theorem conjugate_generic_restriction
    (ha : genLeg forget ≫ j U = j V ≫ modelLeg (normalLeft))
    (hb : genLeg translate ≫ j U = j V ≫ modelLeg (normalRight)) :
    conjugateCoefficient = (correspondenceCoefficient ha hb (refinementCoefficient)).app r := by
  have hp := congrArg (fun t => t.app r)
    (generic_trait_pasting Kp hRep hEtale v dualityNaturality existence geometry
      hGen q hRigid U ρ ℓ lam g ha hb)
  have hm := congrArg (fun t => t.app r)
    (correspondenceCoefficient_intertwine ha hb (η).hom (traitRefinement) (refinementCoefficient)
      (transportCorrespondenceCoefficient_comp (η) (traitRefinement)))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, correspondenceProjectionIso_hom_app] at hp hm
  let e := (I[j U]).map ((η).hom.app r)
  let a := genLeg forget
  let b := genLeg translate
  let proj := (projectionInverseImageIso Oλ (modelIso U).hom (J U) (j U) rfl).app
    ((pointSystem).obj r)
  let raw := (pointCoefficient).app r
  let refined := (correspondenceCoefficient ha hb (traitRefinement)).app r
  let transported := (correspondenceCoefficient ha hb (refinementCoefficient)).app r
  change I[b].map proj.hom ≫ raw = refined ≫ I[a].map proj.hom at hp
  change I[b].map e ≫ transported = refined ≫ I[a].map e at hm
  have he := generic_coefficients_comparison Kp hRep hEtale v dualityNaturality existence
    geometry hGen q hRigid U ρ ℓ lam r
  change e ≫ (compare) = proj.hom at he
  let : IsIso (e ≫ (compare)) := by
    rw [he]
    infer_instance
  let : IsIso (compare) := IsIso.of_isIso_comp_left e (compare)
  let c := asIso (I[a].map (compare))
  apply (cancel_epi (I[b].map e)).mp
  apply (cancel_mono c.hom).mp
  change (I[b].map e ≫ I[b].map (compare) ≫ raw ≫ c.inv) ≫ c.hom =
    (I[b].map e ≫ transported) ≫ c.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← (I[b]).map_comp_assoc e (compare), he, hp, reassoc_of% hm]
  change refined ≫ I[a].map proj.hom = refined ≫ I[a].map e ≫ I[a].map (compare)
  rw [← (I[a]).map_comp, he]

/-- Restriction of the integral coefficient to the generic normal refinement
is the point-count coefficient in the conjugate-place generic frames. -/
theorem cmHarrisPointCountHeckeConjugateGenericCoefficientAtLegs_eq_restriction
    {a b : (schemes).obj (wide V) ⟶ (schemes).obj (wide U)}
    (h₁ : genLeg forget = a) (h₂ : genLeg translate = b)
    (ha : a ≫ j U = j V ≫ modelLeg (normalLeft))
    (hb : b ≫ j U = j V ≫ modelLeg (normalRight)) :
    cmHarrisPointCountHeckeConjugateGenericCoefficientAtLegs Kp hRep hEtale v dualityNaturality
        existence geometry hGen q hRigid U ρ ℓ lam g r h₁ h₂ =
      (correspondenceCoefficient ha hb (refinementCoefficient)).app r := by
  subst a
  subst b
  rw [cmHarrisPointCountHeckeConjugateGenericCoefficientAtLegs,
    inverseImageCongr_refl, inverseImageCongr_refl]
  change 𝟙 _ ≫ (conjugateCoefficient) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  exact conjugate_generic_restriction Kp hRep hEtale v dualityNaturality existence geometry
    hGen q hRigid U ρ ℓ lam g r ha hb

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

