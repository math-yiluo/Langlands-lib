import Langlands.Shimura.PEL.HarrisKottwitzNormalGenericFrame
import Langlands.Shimura.PEL.HarrisKottwitzPointCountHeckeCovers
import Langlands.AlgebraicGeometry.TraitModelGeometry

/-! # Generic charts of the point-count Hecke frame -/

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
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.KottwitzPointCount Langlands.Shimura.KottwitzUnramified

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

local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
private local instance : (w).1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := (w).2
local notation "wide" V:arg => Kp.smallProductLevelFunctor.obj V
local notation "models" => cmIntegralTraitTower hRep (w).1
local notation "pointModels" => cmHarrisPointCountTraitTower hRep v
local notation "comparison" V:arg =>
  (cmConjugatePlaceModelIso E v).app (cmIntegralRepresentation hRep V).scheme.obj
local notation "schemes" => cmSchemeTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q
local notation "genericInclusion" V:arg => cmIntegralTraitGenericInclusion hRep (w).1 Kp
  dualityNaturality existence geometry hGen q V
local notation "cover" => cmHarrisNormalLefschetzFrameCover D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  q existence geometry hRigid

omit [IsCMField F] in
private theorem comparison_naturality {N B : SmallTameLevel D p} (a : N ⟶ B) :
    ((models).map a).left ≫ (comparison B).hom =
      (comparison N).hom ≫ ((pointModels).map a).left :=
  (cmConjugatePlaceModelIso E v).hom.naturality ((cmIntegralBaseTower hRep).map a).hom

/-- The rational level maps into the point-count trait model by generic inclusion
at the conjugate place and the isomorphism of models. -/
def cmHarrisPointCountGenericInclusion (N : SmallTameLevel D p) :
    ((schemes).obj (wide N)) ⟶ ((pointModels).obj N).left :=
  genericInclusion N ≫ (comparison N).hom

local notation "j" N:arg => cmHarrisPointCountGenericInclusion Kp hRep v dualityNaturality
  existence geometry hGen q N

theorem cmHarrisPointCountGenericInclusion_naturality {N B : SmallTameLevel D p} (a : N ⟶ B) :
    j N ≫ ((pointModels).map a).left = (schemes).map (Kp.smallProductLevelFunctor.map a) ≫ j B := by
  have hn : genericInclusion N ≫ ((models).map a).left =
      (schemes).map (Kp.smallProductLevelFunctor.map a) ≫ genericInclusion B :=
    cmIntegralTraitGenericInclusion_naturality hRep (w).1 Kp dualityNaturality
      existence geometry hGen q a
  calc
    j N ≫ ((pointModels).map a).left =
        genericInclusion N ≫ ((comparison N).hom ≫ ((pointModels).map a).left) :=
      Category.assoc _ _ _
    _ = genericInclusion N ≫ ((models).map a).left ≫ (comparison B).hom :=
      congrArg (genericInclusion N ≫ ·) (comparison_naturality hRep v a).symm
    _ = (genericInclusion N ≫ ((models).map a).left) ≫ (comparison B).hom :=
      (Category.assoc _ _ _).symm
    _ = ((schemes).map (Kp.smallProductLevelFunctor.map a) ≫ genericInclusion B) ≫
        (comparison B).hom :=
      congrArg (· ≫ (comparison B).hom) hn
    _ = (schemes).map (Kp.smallProductLevelFunctor.map a) ≫ j B := Category.assoc _ _ _

/-- The point-count generic inclusion is open, by base change on the conjugate trait. -/
theorem cmHarrisPointCountGenericInclusion_isOpenImmersion (N : SmallTameLevel D p) :
    IsOpenImmersion (j N) := by
  have : IsOpenImmersion (genericInclusion N) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (cmIntegralTraitGenericInclusion_isPullback hRep (w).1 Kp dualityNaturality
        existence geometry hGen q N).flip
      (isOpenImmersion_valuationSubringAtPrime_generic F (w).1)
  change IsOpenImmersion (genericInclusion N ≫ (comparison N).hom)
  infer_instance

variable {V T : SmallCMLevel D} (hTV : T.obj.subgroup ≤ V.obj.subgroup)
variable {Q : ((schemes).obj V).Etale} (b : Q ⟶ cover hTV)
variable {N : SmallTameLevel D p} (hTN : T.obj.subgroup ≤ (wide N).obj.subgroup)

/-- A chart lifted to the rational level `T` gives an étale object over the
point-count model at any tame level whose product level contains `T`. -/
def cmHarrisPointCountGenericChart : (((pointModels).obj N).left).Etale := by
  haveI := cmHarrisPointCountGenericInclusion_isOpenImmersion Kp hRep v dualityNaturality
    existence geometry hGen q N
  haveI := cmSchemeTower_map_etale_of_dominantCriterion D C P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
    existence geometry hRigid DominantUnramifiedEtaleProof.dominantUnramifiedEtale.{0}
    q (smallCMInclusion D hTN)
  exact Scheme.Etale.mk (b.left ≫ (schemes).map (smallCMInclusion D hTN) ≫ j N)

local notation "chart" => cmHarrisPointCountGenericChart Kp hRep v dualityNaturality
  existence geometry hGen q hRigid hTV b hTN

/-- The structural map of a generic chart commutes with forgetting part of the tame level. -/
theorem cmHarrisPointCountGenericChart_over {B : SmallTameLevel D p}
    (hNB : N.obj.subgroup ≤ B.obj.subgroup)
    (hTB : T.obj.subgroup ≤ (wide B).obj.subgroup) :
    (chart).hom ≫ ((pointModels).map (cmSmallTameInclusion hNB)).left =
      b.left ≫ (schemes).map (smallCMInclusion D hTB) ≫ j B := by
  change (b.left ≫ (schemes).map (smallCMInclusion D hTN) ≫ j N) ≫
    ((pointModels).map (cmSmallTameInclusion hNB)).left = _
  rw [Category.assoc, Category.assoc, cmHarrisPointCountGenericInclusion_naturality,
    ← Category.assoc ((schemes).map (smallCMInclusion D hTN)), ← Functor.map_comp]
  congr 2
  apply congrArg (fun d : T ⟶ wide B => (schemes).map d)
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  change 1 * (Kp.productLevelFunctor.map (cmSmallTameInclusion hNB).hom).element = 1
  rw [PrimeLocalHyperspecialLevel.productLevelFunctor_map_element]
  change 1 * (cmPrimeToSplit D p (Fact.out : p.Prime).ne_zero).symm 1 = 1
  rw [map_one, mul_one]

variable [Module.Finite ℚ A] {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (U : SmallTameLevel D p)
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1)
variable (r : ℕᵒᵖ)

private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2
local notation "λlevel" => cmHarrisTameLambdaLevel Kp U ρ ℓ lam (r.unop + 1)
local notation "λcover" =>
  (cmIntegralTraitLambdaCovers Kp hRep hEtale (w).1 dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam).obj.obj (op (r.unop + 1))
local notation "pointCover" => (cmHarrisPointCountLambdaCovers Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam v).obj.obj r

/-- The first projection from the point-count coefficient cover to the
single-place cover on the conjugate trait. -/
def cmHarrisPointCountLambdaCoverProjection : (pointCover).left ⟶ (λcover).left := by
  change Limits.pullback (λcover).hom (comparison U).inv ⟶ (λcover).left
  exact pullback.fst _ _

local notation "projection" => cmHarrisPointCountLambdaCoverProjection Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam r
local notation "coverModel" => cmHarrisPointCountLambdaCoverModelIso Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam v r

private theorem coverModel_hom : (coverModel).hom = projection ≫ (comparison λlevel).hom := rfl

/-- The inverse model comparison followed by the cover projection is the
inverse of the conjugate-place comparison at the coefficient level. -/
theorem cmHarrisPointCountLambdaCoverModelIso_inv_projection :
    (coverModel).inv ≫ projection = (comparison λlevel).inv := by
  rw [← cancel_mono (comparison λlevel).hom, Category.assoc, ← coverModel_hom,
    Iso.inv_hom_id, Iso.inv_hom_id]

variable (g : TameGroup D p)
local notation "frameLevel" => cmHarrisPointCountHeckeFrameLevel Kp U ρ ℓ lam g r
local notation "frameLift" a:arg => cmHarrisPointCountHeckeFrameLift Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v r a

/-- After projection to the conjugate model, the lift is the represented
fine-level arrow on the conjugate trait. -/
theorem cmHarrisPointCountHeckeFrameLift_projection (a : frameLevel ⟶ λlevel) :
    j frameLevel ≫ frameLift a ≫ projection =
      genericInclusion frameLevel ≫ ((models).map a).left := by
  change j frameLevel ≫ ((pointModels).map a).left ≫ (coverModel).inv ≫ projection = _
  rw [cmHarrisPointCountLambdaCoverModelIso_inv_projection]
  change (genericInclusion frameLevel ≫ (comparison frameLevel).hom) ≫
    ((pointModels).map a).left ≫ (comparison λlevel).inv = _
  rw [Category.assoc, ← Category.assoc (comparison frameLevel).hom, ← comparison_naturality hRep v a,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
