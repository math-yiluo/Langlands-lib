import Langlands.Shimura.PEL.HarrisKottwitzPointCountHeckeGenericEvaluation

/-! # Lifting the normal frames to the point-count cover -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.Geometry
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
local notation "cover" => cmHarrisNormalLefschetzFrameCover D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  q existence geometry hRigid
local notation "J" => cmHarrisPointCountGenericInclusion Kp hRep v
  dualityNaturality existence geometry hGen q U
local notation "j" => cmIntegralTraitGenericInclusion hRep (w).1 Kp
  dualityNaturality existence geometry hGen q U
local notation "comparison" =>
  (cmConjugatePlaceModelIso E v).app (cmIntegralRepresentation hRep U).scheme.obj
local notation "λcover" =>
  (cmIntegralTraitLambdaCovers Kp hRep hEtale (w).1 dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam).obj.obj (op k)
local notation "pointCover" => (cmHarrisPointCountLambdaCovers Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam v).obj.obj r
local notation "projection" => cmHarrisPointCountLambdaCoverProjection Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam r
local notation "λgeneric" => (etaleObjectPullback j).obj (λcover)
local notation "pointGeneric" => (etaleObjectPullback J).obj (pointCover)

omit [Module.Finite ℚ A] in
/-- The point-count generic inclusion becomes the conjugate-place inclusion
after transport across the isomorphism of models. -/
theorem cmHarrisPointCountGenericInclusion_comp_comparison_inv : J ≫ (comparison).inv = j := by
  change (j ≫ (comparison).hom) ≫ (comparison).inv = j
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The two generic coefficient covers agree by composition of pullbacks and
the isomorphism between the point-count and conjugate-place models. -/
def cmHarrisPointCountGenericCoverIso : λgeneric ≅ pointGeneric :=
  (etaleObjectPullbackCongr (cmHarrisPointCountGenericInclusion_comp_comparison_inv
    Kp hRep v dualityNaturality existence geometry hGen q U).symm).app (λcover) ≪≫
      (etaleObjectPullbackComp (comparison).inv J).app (λcover)

local notation "genericCoverIso" => cmHarrisPointCountGenericCoverIso Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam r

@[reassoc]
theorem cmHarrisPointCountGenericCoverIso_fst :
    (genericCoverIso).hom.left ≫ pullback.fst (pointCover).hom J ≫ projection =
      pullback.fst (λcover).hom j := by
  let e := (etaleObjectPullbackCongr (cmHarrisPointCountGenericInclusion_comp_comparison_inv
    Kp hRep v dualityNaturality existence geometry hGen q U).symm).app (λcover)
  let d := (etaleObjectPullbackComp (comparison).inv J).app (λcover)
  change (e.hom.left ≫ d.hom.left) ≫
    pullback.fst (pullback.snd (λcover).hom (comparison).inv) J ≫
    pullback.fst (λcover).hom (comparison).inv = _
  rw [Category.assoc]
  exact (congrArg (e.hom.left ≫ ·)
    (etaleObjectPullbackComp_hom_fst_fst (comparison).inv J (λcover))).trans
      (etaleObjectPullbackCongr_hom_fst _ (λcover))

variable {T : SmallCMLevel D} {s t : ℕ}
variable {Q : ((schemes).obj (wide V)).Etale}
variable (f : (⟨Kp.smallProductLevelFunctor.obj V, s⟩ : CMScaledLevel D ρ ℓ.1) ⟶
  ⟨Kp.smallProductLevelFunctor.obj U, t⟩)
variable (hT : T.obj.subgroup ≤ (cmScaledTransportLevel D ℓ.1 ρ f k k).obj.subgroup)
local notation "hTV" => hT.trans (cmScaledTransportLevel_le D ℓ.1 ρ f k k)
variable (b : Q ⟶ cover hTV)

local notation "leg" => (schemes).map f.hom
local notation "λlift" => cmHarrisTransportFrameLambdaLift Kp hRep hEtale w dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam f k hT b

/-- The projection of a normal source frame, expressed on the generic
point-count cover for its leg. -/
def cmHarrisPointCountHeckeGenericFrameLift :
    Q ⟶ (etaleObjectPullback leg).obj (pointGeneric) :=
  (λlift) ≫ (etaleObjectPullback leg).map (genericCoverIso).hom

local notation "lift" => cmHarrisPointCountHeckeGenericFrameLift Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r f hT b

@[reassoc]
theorem cmHarrisPointCountHeckeGenericFrameLift_conjugateProjection :
    (lift).left ≫ pullback.fst (pointGeneric).hom leg ≫
        pullback.fst (pointCover).hom J ≫ projection =
      (λlift).left ≫ pullback.fst (λgeneric).hom leg ≫ pullback.fst (λcover).hom j := by
  change ((λlift).left ≫ ((etaleObjectPullback leg).map (genericCoverIso).hom).left) ≫ _ = _
  simp only [Category.assoc, etaleObjectPullback_map_fst_assoc,
    cmHarrisPointCountGenericCoverIso_fst]

variable (hTN : T.obj.subgroup ≤ (wide N).obj.subgroup)
local notation "λlevel" => cmHarrisTameLambdaLevel Kp U ρ ℓ lam k
local notation "hNZ" => cmHarrisPointCountHeckeFrameLevel_le Kp U ρ ℓ lam g r
local notation "baseLeg" c:arg => ((cmHarrisPointCountTraitTower hRep v).map c).left
local notation "B" => cmHarrisPointCountHeckeRefinementChart Kp hRep v dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g r hTN hTV b
local notation "frameLift" a:arg => cmHarrisPointCountHeckeFrameLift Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v r a

/-- The first coordinate of the generic lift is the fine-level frame used in
the point-count transport calculation. -/
theorem cmHarrisPointCountHeckeGenericFrameLift_fst (a : N ⟶ λlevel) (c : Z ⟶ U)
    (hc : a ≫ cmSmallTameInclusion (cmHarrisTameLambdaLevel_le Kp U ρ ℓ lam k) =
      cmSmallTameInclusion hNZ ≫ c)
    (ha : (Kp.smallProductLevelFunctor.map a).hom.element = f.hom.hom.element) :
    (lift).left ≫ pullback.fst (pointGeneric).hom leg ≫ pullback.fst (pointCover).hom J =
      (B).hom ≫ frameLift a := by
  have : IsIso (projection) := by
    change IsIso (pullback.fst (λcover).hom (comparison).inv)
    infer_instance
  apply (cancel_mono (projection)).mp
  let chartLift := cmHarrisPointCountHeckeFrameChartLift Kp hRep hEtale v dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam g r a c hc B
  have hproj := cmHarrisPointCountHeckeGenericEvaluationFrame_projection Kp hRep hEtale v
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r hTN f hT b a c hc ha
  have hchart := cmHarrisPointCountHeckeFrameChartLift_fst Kp hRep hEtale v dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam g r a c hc B
  calc
    ((lift).left ≫ pullback.fst (pointGeneric).hom leg ≫ pullback.fst (pointCover).hom J) ≫
        projection = (λlift).left ≫ pullback.fst (λgeneric).hom leg ≫ pullback.fst (λcover).hom j := by
      simpa only [Category.assoc] using cmHarrisPointCountHeckeGenericFrameLift_conjugateProjection
        Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r f hT b
    _ = chartLift.left ≫ pullback.fst (pointCover).hom (baseLeg c) ≫ projection := hproj.symm
    _ = ((B).hom ≫ frameLift a) ≫ projection := by
      rw [← Category.assoc]
      exact congrArg (fun z : Q.left ⟶ (pointCover).left => z ≫ projection) hchart

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
