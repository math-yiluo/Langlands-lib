import Langlands.Shimura.Coefficients.EtaleTorsorPullback
import Langlands.Shimura.PEL.HarrisKottwitzConjugatePlaceTrait
import Langlands.Shimura.PEL.HarrisKottwitzIntegralTraitTameTorsor

/-! # Normal tame covers on the point-count trait -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.Global.AdelicFunctoriality
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.KottwitzUnramified
open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits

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
variable {p : ℕ} [Fact p.Prime]
variable {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}
variable {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
variable {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
variable (hRep : IntegralRepresentabilityStatement Dat P hAway compatibility)
variable (v : FinitePlacesAbove F (rationalPrimePlace p))

/-- The selected integral models after base change to the point-count trait. -/
def cmHarrisPointCountTraitTower :
    SmallTameLevel D p ⥤ Over (Spec (.of (CMIntegralTraitRing v.1))) :=
  cmIntegralBaseTower hRep ⋙ ObjectProperty.ι _ ⋙ Over.pullback (traitToPrimeLocal v)

local notation "direct" => cmHarrisPointCountTraitTower hRep v

omit [IsCMField F] in
/-- Finite étaleness of the represented level arrows survives base change to the trait. -/
theorem cmHarrisPointCountTraitTower_finiteEtale
    (hEtale : IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility)
    {U V : SmallTameLevel D p} (f : U ⟶ V) :
    IsFinite ((direct).map f).left ∧ Etale ((direct).map f).left := by
  let X := ((cmIntegralBaseTower hRep).obj U).obj
  let Y := ((cmIntegralBaseTower hRep).obj V).obj
  let a := ((cmIntegralBaseTower hRep).map f).hom
  let b := traitToPrimeLocal v
  have hpb : IsPullback ((direct).map f).left (pullback.fst X.hom b)
      (pullback.fst Y.hom b) a.left := by
    have hs : ((direct).map f).left ≫ pullback.snd Y.hom b =
        pullback.snd X.hom b := Over.w ((direct).map f)
    have hf : ((direct).map f).left ≫ pullback.fst Y.hom b =
        pullback.fst X.hom b ≫ a.left := pullback.lift_fst _ _ _
    refine IsPullback.of_right ?_ hf (IsPullback.of_hasPullback Y.hom b).flip
    rw [hs, Over.w a]
    exact (IsPullback.of_hasPullback X.hom b).flip
  obtain ⟨hf, he⟩ := hEtale f.hom U.property V.property
    (cmIntegralRepresentation hRep U) (cmIntegralRepresentation hRep V)
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) hpb.flip hf,
    MorphismProperty.of_isPullback (P := @Etale) hpb.flip he⟩

variable (Kp : PrimeLocalHyperspecialLevel D C p Dat)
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
variable {U V : SmallTameLevel D p} (hVU : V.obj.subgroup ≤ U.obj.subgroup)
variable [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]

local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
local instance : (w).1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := (w).2
local notation "comparison" U:arg =>
  (cmConjugatePlaceModelIso E v).app (cmIntegralRepresentation hRep U).scheme.obj
local notation "rational" => cmIntegralTraitTower hRep (w).1
local notation "Γ" => U.obj.subgroup ⧸ V.obj.subgroup.subgroupOf U.obj.subgroup
local notation "source" => cmIntegralTraitTameTorsor (U := U) (V := V) Kp hRep hEtale (w).1
  dualityNaturality existence geometry hGen q hRigid hVU

/-- The normal finite étale tame cover, based on the model used for point counts. -/
def cmHarrisPointCountNormalCover : Action ((direct).obj U).left.Etale Γ :=
  (etaleTorsorPullbackFunctor (comparison U).inv Γ).obj source

local notation "cover" => cmHarrisPointCountNormalCover hRep v Kp hEtale
  dualityNaturality existence geometry hGen q hRigid hVU
local notation "projection" => pullback.fst (source).V.hom (comparison U).inv

theorem cmHarrisPointCountNormalCover_isFiniteGeometricTorsor :
    IsFiniteGeometricTorsor ((direct).obj U).left cover :=
  IsFiniteGeometricTorsor.pullback (comparison U).inv source
    (cmIntegralTraitTameTorsor_isFiniteGeometricTorsor Kp hRep hEtale (w).1 dualityNaturality
      existence geometry hGen q hRigid hVU)

/-- The covering scheme is isomorphic to the represented model at the normal level. -/
def cmHarrisPointCountNormalCoverModelIso :
    (cover).V.left ≅ ((direct).obj V).left :=
  asIso projection ≪≫ comparison V

local notation "coverModel" => cmHarrisPointCountNormalCoverModelIso hRep v Kp hEtale
  dualityNaturality existence geometry hGen q hRigid hVU

omit [IsCMField F] in
private theorem comparison_naturality {I J : SmallTameLevel D p} (a : I ⟶ J) :
    ((rational).map a).left ≫ (comparison J).hom =
      (comparison I).hom ≫ ((direct).map a).left :=
  (cmConjugatePlaceModelIso E v).hom.naturality ((cmIntegralBaseTower hRep).map a).hom

/-- The cover projection is the represented forgetting map. -/
@[reassoc] theorem cmHarrisPointCountNormalCoverModelIso_over :
    (coverModel).hom ≫ ((direct).map (cmSmallTameInclusion hVU)).left =
      (cover).V.hom := by
  change (projection ≫ (comparison V).hom) ≫ ((direct).map (cmSmallTameInclusion hVU)).left =
    pullback.snd (source).V.hom (comparison U).inv
  rw [Category.assoc, ← comparison_naturality hRep v (cmSmallTameInclusion hVU), ← Category.assoc]
  change (projection ≫ (source).V.hom) ≫ (comparison U).hom = _
  rw [pullback.condition, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The quotient acts by represented inverse translations on the normal level. -/
@[reassoc] theorem cmHarrisPointCountNormalCoverModelIso_deck (k : U.obj.subgroup) :
    ((cover).ρ (QuotientGroup.mk k)).asHom.left ≫ (coverModel).hom =
      (coverModel).hom ≫ ((direct).map (ObjectProperty.homMk
        (normalInverseArrow U.obj V.obj hVU k))).left := by
  let a : V ⟶ V := ObjectProperty.homMk (normalInverseArrow U.obj V.obj hVU k)
  let action := (etaleTorsorPullbackFunctor (comparison U).inv Γ).obj source
  change (action.ρ (QuotientGroup.mk k)).asHom.left ≫ (projection ≫ (comparison V).hom) =
    (projection ≫ (comparison V).hom) ≫ ((direct).map a).left
  have hp : (action.ρ (QuotientGroup.mk k)).asHom.left ≫ projection =
      projection ≫ ((source).ρ (QuotientGroup.mk k)).asHom.left :=
    etaleTorsorPullbackFunctor_ρ_fst (comparison U).inv source (QuotientGroup.mk k)
  rw [← Category.assoc, hp, Category.assoc, Category.assoc, ← comparison_naturality hRep v a]
  have hk := cmIntegralTraitTameTorsor_ρ_mk Kp hRep hEtale (w).1 dualityNaturality
    existence geometry hGen q hRigid hVU k
  exact congrArg (fun b => projection ≫ b ≫ (comparison V).hom) hk

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
