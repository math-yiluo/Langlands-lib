import Langlands.Shimura.PEL.HarrisKottwitzPointCountHeckeGenericEvaluation
import Langlands.Shimura.Coefficients.EtaleFrameEvaluationSquare

/-! # The point-count Hecke coefficient on the generic normal refinement -/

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

local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
private local instance : (w).1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := (w).2
private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "wide" V:arg => Kp.smallProductLevelFunctor.obj V
local notation "N" => cmHarrisPointCountHeckeFrameLevel Kp U ρ ℓ lam g r
local notation "Z" => cmSmallTameHeckeLevel U g
local notation "V" => cmSmallTameHeckeRefinement U g
local notation "k" => (r.unop + 1)
local notation "schemes" => cmSchemeTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q
local notation "pointInclusion" B:arg => cmHarrisPointCountGenericInclusion Kp hRep v
  dualityNaturality existence geometry hGen q B
local notation "pointModels" => cmHarrisPointCountTraitTower hRep v
local notation "cover" => cmHarrisNormalLefschetzFrameCover D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  q existence geometry hRigid
local notation "λlevel" => cmHarrisTameLambdaLevel Kp U ρ ℓ lam k
local notation "frameLift" a:arg => cmHarrisPointCountHeckeFrameLift Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v r a
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

local notation "Oλ" => CoefficientIntegers lam.1
local notation "Modλ" => ModuleCat.{0} Oλ
local notation "I[" f "]" => inverseImage f Oλ
local notation "genZ" => (schemes).obj (wide V)
local notation "J" => pointInclusion U
local notation "incl" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le U g)
local notation "forget" => cmSmallTameHeckeLeft U g
local notation "translate" => cmSmallTameHeckeRight U g
local notation "baseLeg" c:arg => ((pointModels).map c).left
local notation "α" => pointInclusion V ≫ baseLeg (incl)
local notation "leg" c:arg => (schemes).map (Kp.smallProductLevelFunctor.map (incl ≫ c))
local notation "coeff" => cmHarrisPointCountLambdaCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam v
local notation "hecke" => cmHarrisPointCountHeckeCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "pointCover" => (coeff).covers.action r
local notation "pointModule" => (coeff).modules.action r
local notation "fracCover" => (etaleTorsorPullbackFunctor J _).obj (pointCover)
local notation "F" => (etaleAssociatedFunctor _ (pointCover)).obj (pointModule)
local notation "transport" => cmHarrisTameLambdaStageTransport Kp U ρ ℓ lam g
  (CompletionPadic.residuePrime ℓ.1 ^ (hecke).scaleExponent) (hecke).preservesLattice k
local notation "cmp" => (inverseImageConstantAssociatedMap J Oλ (pointCover)).app (pointModule)
local notation "Const" S:max => constantSheaf (Scheme.smallEtaleTopology S) Modλ

private theorem leg_square (c : Z ⟶ U) : leg c ≫ J = α ≫ baseLeg c := by
  calc
    _ = pointInclusion V ≫ baseLeg (incl ≫ c) :=
      (cmHarrisPointCountGenericInclusion_naturality Kp hRep v dualityNaturality
        existence geometry hGen q (incl ≫ c)).symm
    _ = _ := by rw [Functor.map_comp, Over.comp_left, Category.assoc]

local notation "sq" c:arg => leg_square Kp hRep v dualityNaturality existence geometry hGen q U g c

/-- The point-count coefficient pulled to the generic normal refinement,
    with the forgetting and transporter arrows induced by the tame legs. -/
def cmHarrisPointCountHeckeGenericCoefficient :=
  correspondenceCoefficient (sq forget) (sq translate) (hecke).coefficientMap

local notation "genericCoeff" => cmHarrisPointCountHeckeGenericCoefficient Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g
local notation "hNZ" => cmHarrisPointCountHeckeFrameLevel_le Kp U ρ ℓ lam g r
local notation "d" => baseLeg (cmSmallTameInclusion hNZ)
local notation "refEtale" =>
  (cmHarrisPointCountTraitTower_finiteEtale hRep v hEtale (cmSmallTameInclusion hNZ)).2
local notation "onZ" B:arg => (@EtalePullback.siteMap _ _ d refEtale).obj B
local notation "leftFine" => cmSmallTameHeckeLeft (λlevel) g
local notation "rightFine" => cmSmallTameHeckeRight (λlevel) g
local notation "leftSquare" => cmHarrisPointCountHeckeLeftFrameSquare Kp U ρ ℓ lam g r
local notation "rightSquare" => cmHarrisPointCountHeckeRightFrameSquare Kp U ρ ℓ lam g r
local notation "chartLift" a:arg c:arg hc:arg B:arg =>
  cmHarrisPointCountHeckeFrameChartLift Kp hRep hEtale v dualityNaturality existence geometry
    hGen q hRigid U ρ ℓ lam g r a c hc B

variable {T : SmallCMLevel D} (hTN : T.obj.subgroup ≤ (wide N).obj.subgroup)
variable (hTV : T.obj.subgroup ≤ (wide V).obj.subgroup)
variable {Q : (genZ).Etale} (b : Q ⟶ cover hTV)
local notation "B" => cmHarrisPointCountHeckeRefinementChart Kp hRep v dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g r hTN hTV b

include hEtale in
private theorem refinement_etale : Etale α := by
  have : IsOpenImmersion (pointInclusion V) :=
    cmHarrisPointCountGenericInclusion_isOpenImmersion Kp hRep v dualityNaturality
      existence geometry hGen q V
  have : Etale (baseLeg incl) := (cmHarrisPointCountTraitTower_finiteEtale hRep v hEtale incl).2
  infer_instance

local notation "αEtale" =>
  refinement_etale Kp hRep hEtale v dualityNaturality existence geometry hGen q U g
local notation "onOriginal" => (@EtalePullback.siteMap _ _ α αEtale).obj Q

private theorem chartMap_over : (B).hom ≫ d = Q.hom ≫ α :=
  cmHarrisPointCountHeckeGenericChart_over_refinement Kp hRep v dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam g r hTN hTV b

private def chartMap : onOriginal ⟶ onZ B :=
  MorphismProperty.Over.homMk (𝟙 Q.left) (by
    change 𝟙 Q.left ≫ ((B).hom ≫ d) = Q.hom ≫ α
    rw [Category.id_comp]
    exact chartMap_over Kp hRep v dualityNaturality existence geometry
      hGen q hRigid U ρ ℓ lam g r hTN hTV b)

local notation "bridge" => chartMap Kp hRep hEtale v dualityNaturality existence geometry
  hGen q hRigid U ρ ℓ lam g r hTN hTV b

private theorem chartMap_lift_fst (a : N ⟶ λlevel) (c : Z ⟶ U)
    (hc : a ≫ cmSmallTameInclusion (cmHarrisTameLambdaLevel_le Kp U ρ ℓ lam k) =
      cmSmallTameInclusion hNZ ≫ c) :
    ((bridge) ≫ chartLift a c hc B).left ≫ pullback.fst (pointCover).V.hom (baseLeg c) =
      (B).hom ≫ frameLift a := by
  have ht := cmHarrisPointCountHeckeFrameChartLift_fst Kp hRep hEtale v dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam g r a c hc B
  change (𝟙 _ ≫ (chartLift a c hc B).left) ≫ pullback.fst (pointCover).V.hom (baseLeg c) = _
  rwa [Category.id_comp]

local notation "evalOn" c:arg t:arg => inverseImageAssociatedSectionEvaluation (baseLeg c)
  (pointCover) (pointModule) t
local notation "evalGeneric" c:arg s:arg =>
  ((I[leg c]).map cmp).hom.app (op Q) ≫
    inverseImageAssociatedSectionEvaluation (leg c) (fracCover) (pointModule) s
local notation "x" => (hecke).coefficientMap.app r

private theorem chart_transport :
    (x).hom.app (op onOriginal) ≫ evalOn forget ((bridge) ≫ chartLift leftFine forget leftSquare B) =
    evalOn translate ((bridge) ≫ chartLift rightFine translate rightSquare B) ≫
      ((Const ((pointModels).obj Z).left).map transport).hom.app (op onOriginal) := by
  let l := chartLift leftFine forget leftSquare B
  let u := chartLift rightFine translate rightSquare B
  have h := cmHarrisPointCountHeckeFrameChart_transport Kp hRep hEtale v dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam g r B
  have hn := (x).hom.naturality (bridge).op
  change (I[baseLeg translate].obj F).obj.map (bridge).op ≫ (x).hom.app (op onOriginal) =
    (x).hom.app (op (onZ B)) ≫ (I[baseLeg forget].obj F).obj.map (bridge).op at hn
  let F' := (Const ((pointModels).obj Z).left).obj (pointModule).V
  have hm := (((Const ((pointModels).obj Z).left).map transport).hom).naturality (bridge).op
  change F'.obj.map (bridge).op ≫ _ = _ ≫ F'.obj.map (bridge).op at hm
  have l' := inverseImageAssociatedSectionEvaluation_precomp (baseLeg forget) (pointCover)
    (pointModule) (bridge) l
  have u' := inverseImageAssociatedSectionEvaluation_precomp (baseLeg translate) (pointCover)
    (pointModule) (bridge) u
  let m := (I[baseLeg translate].obj F).obj.map (bridge).op
  have he : IsIso (bridge) := by
    let i : onOriginal ≅ onZ B :=
      { hom := bridge
        inv := MorphismProperty.Over.homMk (𝟙 Q.left) (by
          change 𝟙 Q.left ≫ (Q.hom ≫ α) = (B).hom ≫ d
          rw [Category.id_comp]
          exact (chartMap_over Kp hRep v dualityNaturality existence geometry
            hGen q hRigid U ρ ℓ lam g r hTN hTV b).symm)
        hom_inv_id := by
          apply MorphismProperty.Over.Hom.ext
          exact Category.id_comp _
        inv_hom_id := by
          apply MorphismProperty.Over.Hom.ext
          exact Category.id_comp _ }
    exact i.isIso_hom
  let : IsIso m := (I[baseLeg translate].obj F).obj.map_isIso (bridge).op
  apply (cancel_epi m).mp
  calc
    m ≫ ((x).hom.app (op onOriginal) ≫ evalOn forget ((bridge) ≫ l)) =
        (x).hom.app (op (onZ B)) ≫ (evalOn forget l ≫ F'.obj.map (bridge).op) := by
      rw [← Category.assoc, hn, Category.assoc]
      exact congrArg (fun z => (x).hom.app (op (onZ B)) ≫ z) l'
    _ = (evalOn translate u ≫
        ((Const ((pointModels).obj Z).left).map transport).hom.app (op (onZ B))) ≫
          F'.obj.map (bridge).op :=
      congrArg (fun z : (I[baseLeg translate].obj F).obj.obj (op (onZ B)) ⟶
        F'.obj.obj (op (onZ B)) => z ≫ F'.obj.map (bridge).op) h
    _ = m ≫ (evalOn translate ((bridge) ≫ u) ≫
        ((Const ((pointModels).obj Z).left).map transport).hom.app (op onOriginal)) := by
      rw [Category.assoc, ← hm, ← Category.assoc, ← u', Category.assoc]
      rfl

set_option maxHeartbeats 3000000 in
/-- The transport calculation on a chart of the generic normal refinement.
    The two lifts are determined by their coordinates on the point-count
    coefficient cover. -/
theorem cmHarrisPointCountHeckeGenericCoefficient_sectionEvaluation
    (s₁ : Q ⟶ (etaleObjectPullback (leg forget)).obj (fracCover).V)
    (s₂ : Q ⟶ (etaleObjectPullback (leg translate)).obj (fracCover).V)
    (hs₁ : s₁.left ≫ pullback.fst (fracCover).V.hom (leg forget) ≫ pullback.fst (pointCover).V.hom J =
      (B).hom ≫ frameLift leftFine)
    (hs₂ : s₂.left ≫ pullback.fst (fracCover).V.hom (leg translate) ≫ pullback.fst (pointCover).V.hom J =
      (B).hom ≫ frameLift rightFine) :
    ((genericCoeff).app r).hom.app (op Q) ≫ evalGeneric forget s₁ =
      (evalGeneric translate s₂) ≫ ((Const genZ).map transport).hom.app (op Q) := by
  let _ : Etale α := αEtale
  let l := (bridge) ≫ chartLift leftFine forget leftSquare B
  let u := (bridge) ≫ chartLift rightFine translate rightSquare B
  let sqIso (c : Z ⟶ U) := (inverseImageSquare Oλ J (baseLeg c) (leg c) α (sq c)).app F
  let res (c : Z ⟶ U) := (inverseImageIsoRestriction α Oλ).app (I[baseLeg c].obj F)
  let eConst := (EtalePullback.constantPullbackIso α Modλ).app (pointModule).V
  have hl := inverseImageAssociatedSectionEvaluation_square (baseLeg forget) (pointCover)
    (pointModule) α J (leg forget) (sq forget) l s₁
    (hs₁.trans (chartMap_lift_fst Kp hRep hEtale v dualityNaturality existence geometry
      hGen q hRigid U ρ ℓ lam g r hTN hTV b leftFine forget leftSquare).symm)
  have hu := inverseImageAssociatedSectionEvaluation_square (baseLeg translate) (pointCover)
    (pointModule) α J (leg translate) (sq translate) u s₂
    (hs₂.trans (chartMap_lift_fst Kp hRep hEtale v dualityNaturality existence geometry
      hGen q hRigid U ρ ℓ lam g r hTN hTV b rightFine translate rightSquare).symm)
  change (sqIso forget).hom.hom.app (op Q) ≫ (res forget).hom.hom.app (op Q) ≫
    evalOn forget l ≫ eConst.hom.hom.app (op Q) = _ at hl
  change (sqIso translate).hom.hom.app (op Q) ≫ (res translate).hom.hom.app (op Q) ≫
    evalOn translate u ≫ eConst.hom.hom.app (op Q) = _ at hu
  change (((sqIso translate).hom ≫ I[α].map x ≫ (sqIso forget).inv).hom.app (op Q)) ≫ _ = _
  have ha := congrArg (fun t => t.hom.app (op Q)) ((inverseImageIsoRestriction α Oλ).hom.naturality x)
  change (I[α].map x).hom.app (op Q) ≫ (res forget).hom.hom.app (op Q) =
    (res translate).hom.hom.app (op Q) ≫ (x).hom.app (op onOriginal) at ha
  have hc := congrArg (fun t => t.hom.app (op Q))
    ((EtalePullback.constantPullbackIso α Modλ).hom.naturality transport)
  change ((Const ((pointModels).obj Z).left).map transport).hom.app (op onOriginal) ≫
    eConst.hom.hom.app (op Q) = eConst.hom.hom.app (op Q) ≫ _ at hc
  change _ ≫ evalGeneric forget s₁ = (evalGeneric translate s₂) ≫ _
  rw [← hl, ← hu]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]
  change (sqIso translate).hom.hom.app (op Q) ≫ (I[α].map x).hom.app (op Q) ≫
    (sqIso forget).inv.hom.app (op Q) ≫ (sqIso forget).hom.hom.app (op Q) ≫ _ = _
  have hcancel := congrArg (fun t => t.hom.app (op Q)) (sqIso forget).inv_hom_id
  change (sqIso forget).inv.hom.app (op Q) ≫ (sqIso forget).hom.hom.app (op Q) = 𝟙 _ at hcancel
  have ht := chart_transport Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid
    U ρ ℓ lam g r hTN hTV b
  change (x).hom.app (op onOriginal) ≫ evalOn forget l =
    evalOn translate u ≫
      ((Const ((pointModels).obj Z).left).map transport).hom.app (op onOriginal) at ht
  rw [reassoc_of% hcancel, reassoc_of% ha, reassoc_of% ht, hc]

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
