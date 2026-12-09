import Langlands.Shimura.PEL.HarrisKottwitzNormalLambdaFrameProjection
import Langlands.Shimura.PEL.HarrisKottwitzPointCountHeckeGenericFrame

/-! # Comparison of the normal and point-count Hecke frame lifts -/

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
local notation "genericInclusion" B:arg => cmIntegralTraitGenericInclusion hRep (w).1 Kp
  dualityNaturality existence geometry hGen q B
local notation "pointInclusion" B:arg => cmHarrisPointCountGenericInclusion Kp hRep v
  dualityNaturality existence geometry hGen q B
local notation "models" => cmIntegralTraitTower hRep (w).1
local notation "pointModels" => cmHarrisPointCountTraitTower hRep v
local notation "cover" => cmHarrisNormalLefschetzFrameCover D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  q existence geometry hRigid
local notation "λlevel" => cmHarrisTameLambdaLevel Kp U ρ ℓ lam k
local notation "λcover" => (cmIntegralTraitLambdaCovers Kp hRep hEtale (w).1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam).obj.obj (op k)
local notation "frameLift" a:arg => cmHarrisPointCountHeckeFrameLift Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v r a
local notation "projection" => cmHarrisPointCountLambdaCoverProjection Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam r

variable {T : SmallCMLevel D}
variable (hTN : T.obj.subgroup ≤ (wide N).obj.subgroup)
variable {Q : ((schemes).obj (wide V)).Etale}

/-- View an étale chart of the generic normal refinement as an étale chart
of the point-count model at the common fine Hecke level. -/
def cmHarrisPointCountHeckeRefinementChart
    (hTV : T.obj.subgroup ≤ (wide V).obj.subgroup) (b : Q ⟶ cover hTV) :
    (((pointModels).obj N).left).Etale :=
  cmHarrisPointCountGenericChart Kp hRep v dualityNaturality
    existence geometry hGen q hRigid hTV b hTN

local notation "chart" hT:arg b:arg => cmHarrisPointCountHeckeRefinementChart Kp hRep v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r hTN hT b

/-- The generic chart at the common fine level lies over the normal refinement
of the point-count Hecke intersection. -/
theorem cmHarrisPointCountHeckeGenericChart_over_refinement
    (hTV : T.obj.subgroup ≤ (wide V).obj.subgroup) (b : Q ⟶ cover hTV) :
    (chart hTV b).hom ≫ ((pointModels).map
        (cmSmallTameInclusion (cmHarrisPointCountHeckeFrameLevel_le Kp U ρ ℓ lam g r))).left =
      Q.hom ≫ pointInclusion V ≫ ((pointModels).map
        (cmSmallTameInclusion (cmSmallTameHeckeRefinement_le U g))).left := by
  let hNZ := cmHarrisPointCountHeckeFrameLevel_le Kp U ρ ℓ lam g r
  let hVZ := cmSmallTameHeckeRefinement_le U g
  let hTZ := hTV.trans (smallProductLevel_le Kp hVZ)
  have hb : b.left ≫ (schemes).map (smallCMInclusion D hTV) = Q.hom :=
    MorphismProperty.Over.w b
  have hcomp : smallCMInclusion D hTZ =
      smallCMInclusion D hTV ≫ Kp.smallProductLevelFunctor.map (cmSmallTameInclusion hVZ) := by
    rw [cmSmallTameInclusion_product, smallCMInclusion_trans]
  calc
    _ = b.left ≫ (schemes).map (smallCMInclusion D hTZ) ≫ pointInclusion Z :=
      cmHarrisPointCountGenericChart_over Kp hRep v dualityNaturality existence geometry
        hGen q hRigid hTV b hTN hNZ hTZ
    _ = Q.hom ≫ (schemes).map (Kp.smallProductLevelFunctor.map (cmSmallTameInclusion hVZ)) ≫
        pointInclusion Z := by
      rw [hcomp, Functor.map_comp, Category.assoc, ← Category.assoc b.left, hb]
    _ = _ := congrArg (Q.hom ≫ ·)
      (cmHarrisPointCountGenericInclusion_naturality Kp hRep v dualityNaturality existence geometry
        hGen q (cmSmallTameInclusion hVZ)).symm

variable {s t : ℕ}
variable (f : (⟨Kp.smallProductLevelFunctor.obj V, s⟩ : CMScaledLevel D ρ ℓ.1) ⟶
  ⟨Kp.smallProductLevelFunctor.obj U, t⟩)
variable (hT : T.obj.subgroup ≤ (cmScaledTransportLevel D ℓ.1 ρ f k k).obj.subgroup)
local notation "hTV" => hT.trans (cmScaledTransportLevel_le D ℓ.1 ρ f k k)
variable (b : Q ⟶ cover hTV)
local notation "leg" => (schemes).map f.hom
local notation "lambdaLift" => cmHarrisTransportFrameLambdaLift Kp hRep hEtale w dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam f k hT b

/-- A fine-level lift with the translating element of a scaled leg has the
same single-place cover coordinate as the normal lift for that leg. -/
theorem cmHarrisPointCountHeckeGenericChart_lift_projection (a : N ⟶ λlevel)
    (ha : (Kp.smallProductLevelFunctor.map a).hom.element = f.hom.hom.element) :
    (chart hTV b).hom ≫ frameLift a ≫ projection =
      (lambdaLift).left ≫
        pullback.fst ((etaleObjectPullback (genericInclusion U)).obj (λcover)).hom leg ≫
        pullback.fst (λcover).hom (genericInclusion U) := by
  calc
    _ = b.left ≫ (schemes).map (smallCMInclusion D hTN) ≫ pointInclusion N ≫ frameLift a ≫
        projection := by
      change (b.left ≫ (schemes).map (smallCMInclusion D hTN) ≫ pointInclusion N) ≫ _ = _
      simp only [Category.assoc]
    _ = b.left ≫ (schemes).map (smallCMInclusion D hTN) ≫ genericInclusion N ≫
        ((models).map a).left := by
      rw [cmHarrisPointCountHeckeFrameLift_projection]
    _ = _ := (cmHarrisTransportFrameLambdaLift_fst Kp hRep hEtale w dualityNaturality
      existence geometry hGen q hRigid U ρ ℓ lam f k hT b hTN a ha).symm

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
