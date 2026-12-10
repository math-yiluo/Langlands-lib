import Langlands.Shimura.PEL.HarrisKottwitzPointCountHeckeFrameComparison
import Langlands.Shimura.PEL.HarrisKottwitzPointCountHeckeCoefficientConstruction
import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaFrameTransport
import Langlands.Shimura.Coefficients.EtaleFrameEvaluationComposition

/-! # Point-count Hecke coefficient evaluation in a fine-level chart -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleCohomologyAction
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

section ProjectedEvaluation

variable {R : Type} [CommRing R] {X Z S : Scheme.{0}} {G : Type} [Group G]
variable (f : Z ⟶ X) (d : S ⟶ Z) [Etale d]
variable (Y : Action X.Etale G) (M : Action (ModuleCat.{0} R) G)
variable (a : S ⟶ Y.V.left) (ha : a ≫ Y.V.hom = d ≫ f) (B : S.Etale)

local notation "A" => (etaleAssociatedFunctor X Y).obj M
local notation "Const" T:max => constantSheaf (Scheme.smallEtaleTopology T) (ModuleCat.{0} R)
local notation "projectedChart" => (EtalePullback.siteMap d).obj B

private def projectedFrame : projectedChart ⟶ (etaleObjectPullback f).obj Y.V :=
  MorphismProperty.Over.homMk (pullback.lift (B.hom ≫ a) (B.hom ≫ d) (by
    simp only [Category.assoc, ha])) (pullback.lift_snd _ _ _)

private theorem projectedFrame_fst :
    (projectedFrame f d Y a ha B).left ≫ pullback.fst Y.V.hom f = B.hom ≫ a :=
  pullback.lift_fst _ _ _

variable [Etale (d ≫ f)]

private def compositeFrame : (EtalePullback.siteMap (d ≫ f)).obj B ⟶ Y.V :=
  MorphismProperty.Over.homMk (B.hom ≫ a) (by
    change (B.hom ≫ a) ≫ Y.V.hom = B.hom ≫ (d ≫ f)
    rw [Category.assoc, ha])

private def compositeEvaluation :
    ((inverseImage f R ⋙ inverseImage d R).obj A).obj.obj (op B) ⟶
      ((Const S).obj M.V).obj.obj (op B) :=
  (((inverseImageComp R f d).app A ≪≫ (inverseImageIsoRestriction (d ≫ f) R).app A).hom).hom.app
      (op B) ≫
    etaleAssociatedSectionEvaluation Y M ((EtalePullback.siteMap (d ≫ f)).obj B)
      (compositeFrame f d Y a ha B) ≫
    ((EtalePullback.constantPullbackIso (d ≫ f) (ModuleCat.{0} R)).hom.app M.V).hom.app (op B)

private theorem compositeEvaluation_projected :
    compositeEvaluation f d Y M a ha B =
      ((inverseImageIsoRestriction d R).hom.app ((inverseImage f R).obj A)).hom.app (op B) ≫
        inverseImageAssociatedSectionEvaluation f Y M (projectedFrame f d Y a ha B) ≫
        ((EtalePullback.constantPullbackIso d (ModuleCat.{0} R)).hom.app M.V).hom.app (op B) := by
  let b : B ⟶ (etaleObjectPullback (d ≫ f)).obj Y.V :=
    MorphismProperty.Over.homMk (pullback.lift (B.hom ≫ a) B.hom (by
      simp only [Category.assoc, ha])) (pullback.lift_snd _ _ _)
  have hb : b.left ≫ pullback.fst Y.V.hom (d ≫ f) = B.hom ≫ a := pullback.lift_fst _ _ _
  have h := inverseImageAssociatedSectionEvaluation_comp_etale f d Y M b
    (projectedFrame f d Y a ha B) (hb.trans (projectedFrame_fst f d Y a ha B).symm)
  rw [inverseImageAssociatedSectionEvaluation_etale] at h
  have hframe : (EtalePullback.siteMap (d ≫ f)).map b ≫ etalePullbackProjection (d ≫ f) Y.V =
      compositeFrame f d Y a ha B := by
    apply MorphismProperty.Over.Hom.ext
    exact hb
  rw [hframe, ← Category.assoc] at h
  exact h

end ProjectedEvaluation

private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "k" => (r.unop + 1)
local notation "Oλ" => CoefficientIntegers lam.1
local notation "Modλ" => ModuleCat.{0} Oλ
local notation "pointModels" => cmHarrisPointCountTraitTower hRep v
local notation "Z" => cmSmallTameHeckeLevel U g
local notation "N" => cmHarrisPointCountHeckeFrameLevel Kp U ρ ℓ lam g r
local notation "λlevel" => cmHarrisTameLambdaLevel Kp U ρ ℓ lam k
local notation "hNZ" => cmHarrisPointCountHeckeFrameLevel_le Kp U ρ ℓ lam g r
local notation "d" => ((pointModels).map (cmSmallTameInclusion hNZ)).left
local notation "baseLeg" c:arg => ((pointModels).map c).left
local notation "coeff" => cmHarrisPointCountLambdaCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam v
local notation "pointCover" => (coeff).covers.action r
local notation "pointModule" => (coeff).modules.action r
local notation "hecke" => cmHarrisPointCountHeckeCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "weight" => (CompletionPadic.residuePrime ℓ.1 ^ (hecke).scaleExponent)
local notation "transport" => cmHarrisTameLambdaStageTransport Kp U ρ ℓ lam g weight
  (hecke).preservesLattice k
local notation "frameLift" a:arg => cmHarrisPointCountHeckeFrameLift Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v r a
local notation "leftFine" => cmSmallTameHeckeLeft (λlevel) g
local notation "rightFine" => cmSmallTameHeckeRight (λlevel) g
local notation "leftLeg" => cmSmallTameHeckeLeft U g
local notation "rightLeg" => cmSmallTameHeckeRight U g
local notation "leftSquare" => cmHarrisPointCountHeckeLeftFrameSquare Kp U ρ ℓ lam g r
local notation "rightSquare" => cmHarrisPointCountHeckeRightFrameSquare Kp U ρ ℓ lam g r

local notation "refEtale" =>
  (cmHarrisPointCountTraitTower_finiteEtale hRep v hEtale (cmSmallTameInclusion hNZ)).2
local notation "onZ" B:arg => (@EtalePullback.siteMap _ _ d refEtale).obj B

private theorem lift_over (a : N ⟶ λlevel) (c : Z ⟶ U)
    (hc : a ≫ cmSmallTameInclusion (cmHarrisTameLambdaLevel_le Kp U ρ ℓ lam k) =
      cmSmallTameInclusion hNZ ≫ c) :
    frameLift a ≫ (pointCover).V.hom = d ≫ baseLeg c :=
  cmHarrisPointCountHeckeFrameLift_over Kp hRep hEtale dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam g v r a c hc

/-- The fine-level frame viewed over the Hecke intersection, with its lift to
    the coefficient cover pulled back along the specified leg. -/
def cmHarrisPointCountHeckeFrameChartLift (a : N ⟶ λlevel) (c : Z ⟶ U)
    (hc : a ≫ cmSmallTameInclusion (cmHarrisTameLambdaLevel_le Kp U ρ ℓ lam k) =
      cmSmallTameInclusion hNZ ≫ c) (B : (((pointModels).obj N).left).Etale) :
    onZ B ⟶ (etaleObjectPullback (baseLeg c)).obj (pointCover).V := by
  letI : Etale d := refEtale
  exact projectedFrame (baseLeg c) d (pointCover) (frameLift a)
    (lift_over Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r
      a c hc) B

local notation "chartLift" a:arg c:arg hc:arg B:arg =>
  cmHarrisPointCountHeckeFrameChartLift Kp hRep hEtale v dualityNaturality existence geometry
    hGen q hRigid U ρ ℓ lam g r a c hc B

/-- The lift over the Hecke intersection has the original fine-level point-count
    coefficient cover coordinate. -/
theorem cmHarrisPointCountHeckeFrameChartLift_fst (a : N ⟶ λlevel) (c : Z ⟶ U)
    (hc : a ≫ cmSmallTameInclusion (cmHarrisTameLambdaLevel_le Kp U ρ ℓ lam k) =
      cmSmallTameInclusion hNZ ≫ c) (B : (((pointModels).obj N).left).Etale) :
    (chartLift a c hc B).left ≫ pullback.fst (pointCover).V.hom (baseLeg c) =
      B.hom ≫ frameLift a := by
  let _ : Etale d := refEtale
  exact projectedFrame_fst (baseLeg c) d (pointCover) (frameLift a) _ B

local notation "frameEval" c:arg t:arg => inverseImageAssociatedSectionEvaluation (baseLeg c)
  (pointCover) (pointModule) t
local notation "ConstZ" => constantSheaf (((pointModels).obj Z).left.smallEtaleTopology) Modλ

/-- On a chart from the common fine level, the point-count Hecke coefficient
    acts by the scaled lattice map in the two projected frames. -/
theorem cmHarrisPointCountHeckeFrameChart_transport (B : (((pointModels).obj N).left).Etale) :
    ((hecke).coefficientMap.app r).hom.app (op (onZ B)) ≫
      frameEval leftLeg (chartLift leftFine leftLeg leftSquare B) =
    frameEval rightLeg (chartLift rightFine rightLeg rightSquare B) ≫
      ((ConstZ).map transport).hom.app (op (onZ B)) := by
  let _ : Etale d := refEtale
  let _ : Etale (baseLeg leftLeg) :=
    (cmHarrisPointCountTraitTower_finiteEtale hRep v hEtale leftLeg).2
  let _ : Etale (baseLeg rightLeg) :=
    (cmHarrisPointCountTraitTower_finiteEtale hRep v hEtale rightLeg).2
  let l := lift_over Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid
    U ρ ℓ lam g r leftFine leftLeg leftSquare
  let u := lift_over Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid
    U ρ ℓ lam g r rightFine rightLeg rightSquare
  let x := (hecke).coefficientMap.app r
  let A := ((etaleAssociatedFunctor _ (pointCover)).obj (pointModule))
  let e (f : _ ⟶ ((pointModels).obj U).left) :=
    ((inverseImageIsoRestriction d Oλ).hom.app ((inverseImage f Oλ).obj A)).hom.app (op B)
  let φ := ((EtalePullback.constantPullbackIso d Modλ).hom.app (pointModule).V).hom.app (op B)
  let C₁ := constantSheaf (((pointModels).obj N).left.smallEtaleTopology) Modλ
  have h := (hecke).transport_evaluation r B
  change ((inverseImage d Oλ).map x).hom.app (op B) ≫
      compositeEvaluation (baseLeg leftLeg) d (pointCover) (pointModule) (frameLift leftFine) l B =
    compositeEvaluation (baseLeg rightLeg) d (pointCover) (pointModule) (frameLift rightFine) u B ≫
      (C₁.map (𝟙 _ ≫ transport ≫ 𝟙 _)).hom.app (op B) at h
  rw [Category.id_comp, Category.comp_id, compositeEvaluation_projected,
    compositeEvaluation_projected] at h
  change ((inverseImage d Oλ).map x).hom.app (op B) ≫ e (baseLeg leftLeg) ≫
      frameEval leftLeg (chartLift leftFine leftLeg leftSquare B) ≫ φ =
    (e (baseLeg rightLeg) ≫ frameEval rightLeg (chartLift rightFine rightLeg rightSquare B) ≫ φ) ≫
      (C₁.map transport).hom.app (op B) at h
  have hn := congrArg (fun t => t.hom.app (op B)) ((inverseImageIsoRestriction d Oλ).hom.naturality x)
  change ((inverseImage d Oλ).map x).hom.app (op B) ≫ e (baseLeg leftLeg) =
      e (baseLeg rightLeg) ≫ x.hom.app (op (onZ B)) at hn
  have hc := congrArg (fun t => t.hom.app (op B))
    ((EtalePullback.constantPullbackIso d Modλ).hom.naturality transport)
  change ((ConstZ).map transport).hom.app (op (onZ B)) ≫ φ =
      φ ≫ (C₁.map transport).hom.app (op B) at hc
  rw [reassoc_of% hn] at h
  simp only [Category.assoc, ← hc] at h
  let E := sheafToPresheaf (((pointModels).obj N).left.smallEtaleTopology) Modλ ⋙
    (CategoryTheory.evaluation _ _).obj (op B)
  let i := E.mapIso ((EtalePullback.constantPullbackIso d Modλ).app (pointModule).V)
  let j := E.mapIso ((inverseImageIsoRestriction d Oλ).app ((inverseImage (baseLeg rightLeg) Oλ).obj A))
  let : Mono φ := by
    change Mono i.hom
    infer_instance
  let : Epi (e (baseLeg rightLeg)) := by
    change Epi j.hom
    infer_instance
  exact (cancel_mono φ).mp ((cancel_epi (e (baseLeg rightLeg))).mp (by
    simpa only [Category.assoc] using h))

local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
private local instance : (w).1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := (w).2

local notation "wide" V:arg => Kp.smallProductLevelFunctor.obj V
local notation "V" => cmSmallTameHeckeRefinement U g
local notation "schemes" => cmSchemeTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q
local notation "cover" => cmHarrisNormalLefschetzFrameCover D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  q existence geometry hRigid
local notation "j" => cmIntegralTraitGenericInclusion hRep (w).1 Kp dualityNaturality
  existence geometry hGen q U
local notation "λcover" => (cmIntegralTraitLambdaCovers Kp hRep hEtale (w).1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam).obj.obj (op k)
local notation "projection" => cmHarrisPointCountLambdaCoverProjection Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam r

variable {T : SmallCMLevel D} (hTN : T.obj.subgroup ≤ (wide N).obj.subgroup)
variable {Q : ((schemes).obj (wide V)).Etale} {s t : ℕ}
variable (f : (⟨Kp.smallProductLevelFunctor.obj V, s⟩ : CMScaledLevel D ρ ℓ.1) ⟶
  ⟨Kp.smallProductLevelFunctor.obj U, t⟩)
variable (hT : T.obj.subgroup ≤ (cmScaledTransportLevel D ℓ.1 ρ f k k).obj.subgroup)
local notation "hTV" => hT.trans (cmScaledTransportLevel_le D ℓ.1 ρ f k k)
variable (b : Q ⟶ cover hTV)
local notation "B" => cmHarrisPointCountHeckeRefinementChart Kp hRep v dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g r hTN hTV b
local notation "λlift" => cmHarrisTransportFrameLambdaLift Kp hRep hEtale w dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam f k hT b

/-- In the generic chart the projected evaluation frame and the corresponding
    normal leg have the same coordinate on the conjugate-place coefficient cover. -/
theorem cmHarrisPointCountHeckeGenericEvaluationFrame_projection (a : N ⟶ λlevel) (c : Z ⟶ U)
    (hc : a ≫ cmSmallTameInclusion (cmHarrisTameLambdaLevel_le Kp U ρ ℓ lam k) =
      cmSmallTameInclusion hNZ ≫ c)
    (ha : (Kp.smallProductLevelFunctor.map a).hom.element = f.hom.hom.element) :
    (chartLift a c hc B).left ≫ pullback.fst (pointCover).V.hom (baseLeg c) ≫ projection =
      (λlift).left ≫
        pullback.fst ((etaleObjectPullback j).obj (λcover)).hom ((schemes).map f.hom) ≫
        pullback.fst (λcover).hom j := by
  rw [← Category.assoc, cmHarrisPointCountHeckeFrameChartLift_fst, Category.assoc]
  exact cmHarrisPointCountHeckeGenericChart_lift_projection Kp hRep hEtale v dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam g r hTN f hT b a ha

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
