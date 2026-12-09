import Langlands.Shimura.PEL.HarrisKottwitzIntegralTraitCoefficients
import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaStageCovers

/-! # The explicit associated sheaf of the integral Harris coefficient model -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open ModuleCat NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Cohomology
open Langlands.Geometry.EtaleInverseImage Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.Geometry Langlands.Geometry.EtaleCohomologyAction
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped Pointwise

set_option autoImplicit false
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
local notation "level" k:arg => cmHarrisTameCoefficientLevel Kp ρ ℓ U m hm k
local notation "fullLe" k:arg => cmHarrisTameCoefficientLevel_le Kp ρ ℓ U m hm k
local notation "fullTorsor" k:arg => cmIntegralTraitFullCoefficientTorsor Kp hRep hEtale v.1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ k
local notation "fullStage" k:arg => cmHarrisTameFullStageAction Kp U ρ ℓ k
local notation "explicitSheaf" k:arg => (etaleAssociatedFunctor X (fullTorsor k)).obj (fullStage k)
local notation "coefficientLevel" k:arg => cmHarrisCoefficientLevel D ρ ℓ.1 (wide U) m hm k
local notation "coefficientDiagram" => cmHarrisCoefficientDiagram D ρ ℓ.1 (wide U) m hm
local notation "system" => cmHarrisCoefficientSystem D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q (wide U)
  ρ ℓ.1 m hm existence geometry (hRigid (wide U))
local notation "genericCover" Z:arg hZU:arg => cmNormalGeometricTorsor_of_dominantCriterion D C
  P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  P.square P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  (wide U) Z hZU q existence geometry (hRigid (wide U))
  DominantUnramifiedEtaleProof.dominantUnramifiedEtale.{0}

private local instance (V : SmallTameLevel D p)
    [((V.obj.subgroup).subgroupOf U.obj.subgroup).Normal] :
    ((wide V).obj.subgroup.subgroupOf (wide U).obj.subgroup).Normal :=
  smallProductLevel_normal Kp

private local instance (k : ℕ) : ((level k).obj.subgroup.subgroupOf U.obj.subgroup).Normal :=
  cmHarrisTameCoefficientLevel_normal Kp ρ ℓ U m hm k

private def tameStageGenericIso {V : SmallTameLevel D p}
    [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal] (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (Z : SmallCMLevel D) (hVZ : wide V = Z) (hZU : Z.obj.subgroup ≤ (wide U).obj.subgroup)
    [(Z.obj.subgroup.subgroupOf (wide U).obj.subgroup).Normal]
    (M : Action (ModuleCat.{0} R) (SmallCMResidualGroup D (wide U) Z)) :
    (inverseImage j R).obj ((etaleAssociatedFunctor X
      (cmIntegralTraitTameTorsor Kp hRep hEtale v.1 dualityNaturality existence geometry hGen q
        hRigid hVU)).obj ((Action.res (ModuleCat.{0} R)
          ((cmTameResidualEquiv (U := U) (V := V) Kp).trans
            (QuotientGroup.quotientMulEquivOfEq (congrArg
              (fun T : SmallCMLevel D => T.obj.subgroup.subgroupOf (wide U).obj.subgroup)
                hVZ))).toMonoidHom).obj M)) ≅
      (etaleAssociatedFunctor (Y).left (genericCover Z hZU).val).obj M := by
  subst Z
  let e := cmTameResidualEquiv (U := U) (V := V) Kp
  have hKernel :
      (wide V).obj.subgroup.subgroupOf (wide U).obj.subgroup =
        (wide V).obj.subgroup.subgroupOf (wide U).obj.subgroup := rfl
  let φ := (e.trans (QuotientGroup.quotientMulEquivOfEq hKernel)).toMonoidHom
  have hφ (g : U.obj.subgroup ⧸ (V.obj.subgroup.subgroupOf U.obj.subgroup)) : φ g = e g := by
    change QuotientGroup.quotientMulEquivOfEq hKernel (e g) = e g
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (e g)
    rw [← hx, QuotientGroup.quotientMulEquivOfEq_mk]
  let Tn := cmIntegralTraitNormalTorsor hRep hEtale v.1 Kp dualityNaturality
    existence geometry hGen q hRigid hVU
  let Tt := cmIntegralTraitTameTorsor Kp hRep hEtale v.1 dualityNaturality
    existence geometry hGen q hRigid hVU
  let hTn := cmIntegralTraitNormalTorsor_isFiniteGeometricTorsor hRep hEtale v.1 Kp dualityNaturality
    existence geometry hGen q hRigid hVU
  let hTt := cmIntegralTraitTameTorsor_isFiniteGeometricTorsor Kp hRep hEtale v.1 dualityNaturality
    existence geometry hGen q hRigid hVU
  let a : Tt ⟶ (Action.res (X).Etale φ).obj Tn :=
    { hom := 𝟙 Tn.V
      comm := fun g => by
        change (Tn.ρ (e g)).asHom ≫ 𝟙 _ = 𝟙 _ ≫ (Tn.ρ (φ g)).asHom
        rw [Category.comp_id, Category.id_comp, hφ] }
  let c := 𝟙 ((Action.res (ModuleCat.{0} R) φ).obj M)
  letI := etaleAssociatedCoverComparison X _ _ Tn Tt hTn hTt φ a R M
  let b := cmIntegralTraitNormalTorsor_genericComparison hRep hEtale v.1 Kp dualityNaturality
    existence geometry hGen q hRigid hVU
  exact ((inverseImage j R).mapIso (asIso (etaleCrossCoverMap X φ a c))).symm ≪≫
    etaleAssociatedInverseImageIso R j Tn hTn (genericCover (wide V) hZU).val
      (genericCover (wide V) hZU).property b M

/-- The explicit full coefficient sheaf on the integral tame cover restricts to
the original Harris coefficient sheaf. -/
def cmIntegralTraitTameCoefficientGenericIso (k : ℕ) :
    (inverseImage j R).obj (explicitSheaf k) ≅ (system).obj (op k) :=
  tameStageGenericIso Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid U ℓ
    (fullLe k) (coefficientLevel k)
    (cmHarrisTameCoefficientLevel_product Kp ρ ℓ U m hm k)
    (cmHarrisCoefficientLevel_le D ρ ℓ.1 (wide U) m hm k) ((coefficientDiagram).action (op k))

variable (hProper : IntegralDivisionProperStatement Dat P hAway compatibility)
variable (hdiv : D.IsDivision) (hℓ : ℓ.1 ≠ rationalPrimePlace p)

local notation "chosen" => cmIntegralTraitCoefficientModel ρ hRep hEtale v Kp dualityNaturality
  existence geometry hGen q hRigid ℓ U hProper hdiv hℓ
local notation "chosenSheaf" k:arg => (chosen).coefficients.obj (op k)
local notation "explicitGeneric" k:arg => cmIntegralTraitTameCoefficientGenericIso Kp hRep hEtale
  v dualityNaturality existence geometry hGen q hRigid U ρ ℓ k

private def chosenStageIso (k : ℕ) :
    { e : chosenSheaf k ≅ explicitSheaf k //
      (inverseImage j R).map e.hom = ((chosen).genericComparison.app (op k)).hom ≫
        (explicitGeneric k).inv } := by
  let cmp := (chosen).genericComparison.app (op k) ≪≫ (explicitGeneric k).symm
  letI := cmIntegralTraitTower_smooth hRep v.1 U
  letI : Finite (fullStage k).V := cmHarrisCoefficientDiagram_finite D ρ ℓ.1 (wide U) m hm (op k)
  have hExplicit : IsFiniteLocallyConstantEtaleSheaf (explicitSheaf k) :=
    etaleAssociated_isFiniteLocallyConstant (fullTorsor k)
      (cmIntegralTraitFullCoefficientTorsor_isFiniteGeometricTorsor Kp hRep hEtale v.1
        dualityNaturality existence geometry hGen q hRigid U ρ ℓ k) (fullStage k)
  have homLift := inverseImage_map_bijective_of_smoothTrait (Y).hom ((models).obj U).hom j
    (chosen).genericPullback (F := chosenSheaf k) hExplicit
  have invLift := inverseImage_map_bijective_of_smoothTrait (Y).hom ((models).obj U).hom j
    (chosen).genericPullback (F := explicitSheaf k) ((chosen).finiteLocallyConstant (op k))
  let hom := (homLift.surjective cmp.hom).choose
  let inv := (invLift.surjective cmp.inv).choose
  have hHom : (inverseImage j R).map hom = cmp.hom := (homLift.surjective cmp.hom).choose_spec
  have hInv : (inverseImage j R).map inv = cmp.inv := (invLift.surjective cmp.inv).choose_spec
  refine ⟨⟨hom, inv, ?_, ?_⟩, hHom⟩
  · apply (inverseImage_map_bijective_of_smoothTrait (Y).hom ((models).obj U).hom j
      (chosen).genericPullback ((chosen).finiteLocallyConstant (op k))).injective
    rw [Functor.map_comp, hHom, hInv, Iso.hom_inv_id]
    exact ((inverseImage j R).map_id _).symm
  · apply (inverseImage_map_bijective_of_smoothTrait (Y).hom ((models).obj U).hom j
      (chosen).genericPullback hExplicit).injective
    rw [Functor.map_comp, hInv, hHom, Iso.inv_hom_id]
    exact ((inverseImage j R).map_id _).symm

/-- Each chosen model sheaf is canonically isomorphic to the explicit
associated sheaf of the full integral tame cover. -/
def cmIntegralTraitTameCoefficientModelIso (k : ℕ) : chosenSheaf k ≅ explicitSheaf k :=
  (chosenStageIso Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ
    hProper hdiv hℓ k).val

/-- The isomorphism of integral sheaves identifies the two comparisons with the
original generic coefficient sheaf. -/
@[reassoc] theorem cmIntegralTraitTameCoefficientModelIso_generic (k : ℕ) :
    (inverseImage j R).map (cmIntegralTraitTameCoefficientModelIso Kp hRep hEtale v
      dualityNaturality existence geometry hGen q hRigid U ρ ℓ hProper hdiv hℓ k).hom ≫
        (explicitGeneric k).hom = ((chosen).genericComparison.app (op k)).hom := by
  let e := chosenStageIso Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ
    hProper hdiv hℓ k
  change (inverseImage j R).map e.val.hom ≫ (explicitGeneric k).hom = _
  rw [e.property, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
