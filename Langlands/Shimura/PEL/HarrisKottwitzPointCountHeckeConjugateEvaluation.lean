import Langlands.Shimura.PEL.HarrisKottwitzPointCountHeckeGenericTransport
import Langlands.Shimura.PEL.HarrisKottwitzPointCountHeckeFrameLift
import Langlands.Shimura.Coefficients.EtaleFrameEvaluationCompositeCover

/-! # Evaluation of the point-count Hecke coefficient in conjugate-place frames -/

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

local notation "wide" V:arg => Kp.smallProductLevelFunctor.obj V
local notation "Z" => cmSmallTameHeckeLevel U g
local notation "V" => cmSmallTameHeckeRefinement U g
local notation "N" => cmHarrisPointCountHeckeFrameLevel Kp U ρ ℓ lam g r
local notation "k" => (r.unop + 1)
local notation "schemes" => cmSchemeTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q
local notation "cover" => cmHarrisNormalLefschetzFrameCover D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  q existence geometry hRigid
local notation "J" => cmHarrisPointCountGenericInclusion Kp hRep v
  dualityNaturality existence geometry hGen q U
local notation "j" => cmIntegralTraitGenericInclusion hRep (w).1 Kp
  dualityNaturality existence geometry hGen q U
local notation "f" =>
  ((cmConjugatePlaceModelIso E v).app (cmIntegralRepresentation hRep U).scheme.obj).inv
local notation "hj" => cmHarrisPointCountGenericInclusion_comp_comparison_inv
  Kp hRep v dualityNaturality existence geometry hGen q U

local notation "Oλ" => CoefficientIntegers lam.1
local notation "Modλ" => ModuleCat.{0} Oλ
local notation "I[" d "]" => inverseImage d Oλ
local notation "genZ" => (schemes).obj (wide V)
local notation "incl" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le U g)
local notation "forget" => cmSmallTameHeckeLeft U g
local notation "translate" => cmSmallTameHeckeRight U g
local notation "leg" c:arg => (schemes).map (Kp.smallProductLevelFunctor.map (incl ≫ c))
local notation "λcovers" => cmIntegralTraitLambdaCovers Kp hRep hEtale (w).1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam
local notation "λcover" => (λcovers).action (op k)
local notation "coeff" => cmHarrisPointCountLambdaCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam v
local notation "hecke" => cmHarrisPointCountHeckeCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "pointCover" => (coeff).covers.action r
local notation "M" => (coeff).modules.action r
local notation "λgeneric" => (etaleTorsorPullbackFunctor j _).obj (λcover)
local notation "pointGeneric" => (etaleTorsorPullbackFunctor J _).obj (pointCover)
local notation "transport" => cmHarrisTameLambdaStageTransport Kp U ρ ℓ lam g
  (CompletionPadic.residuePrime ℓ.1 ^ (hecke).scaleExponent) (hecke).preservesLattice k
local notation "Const" S:max => constantSheaf (Scheme.smallEtaleTopology S) Modλ
local notation "genericCoverIso" => cmHarrisPointCountGenericCoverIso Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam r
local notation "pointCoeff" => cmHarrisPointCountHeckeGenericCoefficient Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g
local notation "κ" c:arg Y:arg => (inverseImageConstantAssociatedMap c Oλ Y).app M

local notation "comparison" => associatedInverseImageProjectionComparison f J hj (λcover) (M)

private instance : IsIso (comparison) := by
  have hY := cmIntegralTraitLambdaCovers_isFiniteGeometricTorsor Kp hRep hEtale (w).1
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam (op k)
  have : IsIso (κ f (λcover)) := by
    change IsIso (((inverseImageConstantAssociatedIso f Oλ (λcover) hY).hom.app (M)))
    infer_instance
  unfold associatedInverseImageProjectionComparison
  infer_instance

/-- The point-count Hecke coefficient expressed on the generic inverse image
of the conjugate-place associated sheaf at exponent `r+1`. -/
def cmHarrisPointCountHeckeConjugateGenericCoefficient :=
  (I[leg translate]).map (comparison) ≫ (pointCoeff).app r ≫
    (asIso ((I[leg forget]).map (comparison))).inv

local notation "conjugateCoeff" => cmHarrisPointCountHeckeConjugateGenericCoefficient Kp hRep
  hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r
local notation "evalConj" c:arg s:arg =>
  ((I[leg c]).map (κ j (λcover))).hom.app (op Q) ≫
    inverseImageAssociatedSectionEvaluation (leg c) (λgeneric) (M) s
private def toPointCountFrame {Q : (genZ).Etale}
    (l : genZ ⟶ (schemes).obj (wide U))
    (s : Q ⟶ (etaleObjectPullback l).obj (λgeneric).V) :
    Q ⟶ (etaleObjectPullback l).obj (pointGeneric).V :=
  s ≫ (etaleObjectPullback l).map (genericCoverIso).hom

local notation "pointLiftOn" => toPointCountFrame Kp hRep hEtale v dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g r
local notation "pointLift" c:arg s:arg => pointLiftOn (leg c) s

/-- The first coordinate of the frame on the point-count cover obtained from
a frame on the conjugate-place pullback. -/
def cmHarrisPointCountHeckeConjugateFrameCoordinate {Q : (genZ).Etale}
    (l : genZ ⟶ (schemes).obj (wide U))
    (s : Q ⟶ (etaleObjectPullback l).obj (λgeneric).V) :
    Q.left ⟶ (pointCover).V.left :=
  (pointLiftOn l s).left ≫ pullback.fst (pointGeneric).V.hom l ≫
    pullback.fst (pointCover).V.hom J

local notation "frameFirst" => cmHarrisPointCountHeckeConjugateFrameCoordinate Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r

private theorem compareFrameEvaluation {Q : (genZ).Etale}
    (l : genZ ⟶ (schemes).obj (wide U))
    (s : Q ⟶ (etaleObjectPullback l).obj (λgeneric).V) :
    ((I[l]).map (comparison)).hom.app (op Q) ≫
        (((I[l]).map (κ J (pointCover))).hom.app (op Q) ≫
          inverseImageAssociatedSectionEvaluation l (pointGeneric) (M) (pointLiftOn l s)) =
      ((I[l]).map (κ j (λcover))).hom.app (op Q) ≫
        inverseImageAssociatedSectionEvaluation l (λgeneric) (M) s := by
  have h := inverseImageAssociatedSectionEvaluation_compositeCover
    (R := Oλ) f J hj (λcover) (M) l s
  simp only [CategoryTheory.Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, Category.assoc] at h ⊢
  exact h

local notation "compareEval" => compareFrameEvaluation Kp hRep hEtale v dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g r

variable {T : SmallCMLevel D} (hTN : T.obj.subgroup ≤ (wide N).obj.subgroup)
variable (hTV : T.obj.subgroup ≤ (wide V).obj.subgroup)
variable {Q : (genZ).Etale} (b : Q ⟶ cover hTV)
local notation "B" => cmHarrisPointCountHeckeRefinementChart Kp hRep v dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g r hTN hTV b
local notation "frameLift" a:arg => cmHarrisPointCountHeckeFrameLift Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v r a
local notation "λlevel" => cmHarrisTameLambdaLevel Kp U ρ ℓ lam k
local notation "leftFine" => cmSmallTameHeckeLeft (λlevel) g
local notation "rightFine" => cmSmallTameHeckeRight (λlevel) g

set_option maxHeartbeats 4500000 in
/-- The point-count transport calculation in frames on the generic pullback
of the conjugate trait cover. -/
theorem cmHarrisPointCountHeckeConjugateGenericCoefficient_sectionEvaluation
    (s₁ : Q ⟶ (etaleObjectPullback (leg forget)).obj (λgeneric).V)
    (s₂ : Q ⟶ (etaleObjectPullback (leg translate)).obj (λgeneric).V)
    (hs₁ : frameFirst (leg forget) s₁ = (B).hom ≫ frameLift leftFine)
    (hs₂ : frameFirst (leg translate) s₂ = (B).hom ≫ frameLift rightFine) :
    (conjugateCoeff).hom.app (op Q) ≫ evalConj forget s₁ =
      (evalConj translate s₂) ≫ ((Const genZ).map transport).hom.app (op Q) := by
  let a (c : Z ⟶ U) := (I[leg c]).map (comparison)
  have hl := compareEval (leg forget) s₁
  have hr := compareEval (leg translate) s₂
  have ht := cmHarrisPointCountHeckeGenericCoefficient_sectionEvaluation Kp hRep hEtale v
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r hTN hTV b
    (pointLift forget s₁) (pointLift translate s₂) hs₁ hs₂
  have hcancel := congrArg (fun t => t.hom.app (op Q)) (asIso (a forget)).inv_hom_id
  change (asIso (a forget)).inv.hom.app (op Q) ≫ (a forget).hom.app (op Q) = 𝟙 _ at hcancel
  change ((a translate ≫ (pointCoeff).app r ≫ (asIso (a forget)).inv).hom.app (op Q)) ≫ _ = _
  rw [← hl, ← hr]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% hcancel]
  exact congrArg (fun z => (a translate).hom.app (op Q) ≫ z) ht

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
