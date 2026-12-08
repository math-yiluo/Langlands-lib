import Langlands.Shimura.PEL.HarrisKottwitzIntegralTraitTorsor
import Langlands.Shimura.PEL.HarrisKottwitzTameCoefficientLevel
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientModel

/-! # The full coefficient system on the integral Harris models -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.GaloisRepresentation
open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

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
variable {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
variable {h : Global.RationalProfiniteIntegerAdeleComparison}
variable {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
variable {compatibility : RelativeFiniteWeilTransitionStatement.{0}}

open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Global.AdelicFunctoriality Langlands.Shimura.Coefficients
open Langlands.Cohomology Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Shimura.PEL.HarrisKottwitz

variable [Module.Finite ℚ A]
variable {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable (hRep : IntegralRepresentabilityStatement Dat P hAway compatibility)
variable (hEtale : IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility)
variable (v : FinitePlacesAbove F (rationalPrimePlace p))
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat)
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

set_option hygiene false in
local instance placeLiesOver : v.1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := v.2

variable (ℓ : PrimeToFinitePlace p) (U : SmallTameLevel D p)

local notation "wide" U:arg => Kp.smallProductLevelFunctor.obj U
local notation "models" => cmIntegralTraitTower hRep v.1
local notation "genericInclusion" => cmIntegralTraitGenericInclusion hRep v.1 Kp dualityNaturality
  existence geometry hGen q U
local notation "m" => harrisCoefficientPrime ℓ.1
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ.1
local notation "R" => HarrisCoefficientIntegers K ℓ.1
local notation "levelOver" => (representedCMOverTower D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality dualityNaturality
  P.polarizationBaseChange compatibility h torsionFiniteEtale
  (chosenCMLevelRepresentation D C P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability P.square P.universality dualityNaturality
    P.polarizationBaseChange compatibility h torsionFiniteEtale q)).obj (wide U)
local notation "system" => cmHarrisCoefficientSystem D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality dualityNaturality
  P.polarizationBaseChange compatibility h torsionFiniteEtale q (wide U) ρ ℓ.1 m hm existence geometry
  (hRigid (wide U))

omit [Module.Finite ℚ A] in
include hEtale in
private theorem cmIntegralTrait_associatedStage (V : SmallTameLevel D p) (Y : SmallCMLevel D)
    (hVY : wide V = Y) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (hYU : Y.obj.subgroup ≤ (wide U).obj.subgroup)
    [(Y.obj.subgroup.subgroupOf (wide U).obj.subgroup).Normal]
    (M : Action (ModuleCat.{0} R) (SmallCMResidualGroup D (wide U) Y)) [Finite M.V]
    (a : ℕ) (hAnn : a • 𝟙 M.V = 0) :
    ∃ N : ModuleSheaf ((models).obj U).left R, IsFiniteLocallyConstantEtaleSheaf N ∧
      a • 𝟙 N = 0 ∧
        Nonempty ((inverseImage genericInclusion R).obj N ≅
          (etaleAssociatedFunctor (levelOver).left
            (cmNormalGeometricTorsor_of_dominantCriterion D C P.preservation P.composition P.unitCoherence
              P.associativity P.comparison P.symmetry P.stability P.square P.universality dualityNaturality
              P.polarizationBaseChange compatibility h torsionFiniteEtale (wide U) Y hYU q
              existence geometry (hRigid (wide U))
              Langlands.AlgebraicGeometry.DominantUnramifiedEtaleProof.dominantUnramifiedEtale.{0}).val).obj M) := by
  subst Y
  let T := cmIntegralTraitNormalTorsor hRep hEtale v.1 Kp dualityNaturality existence geometry hGen q hRigid hVU
  have hT := cmIntegralTraitNormalTorsor_isFiniteGeometricTorsor hRep hEtale v.1 Kp dualityNaturality
    existence geometry hGen q hRigid hVU
  let τ := cmNormalGeometricTorsor_of_dominantCriterion D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality dualityNaturality
    P.polarizationBaseChange compatibility h torsionFiniteEtale (wide U) (wide V) hYU q
    existence geometry (hRigid (wide U))
    Langlands.AlgebraicGeometry.DominantUnramifiedEtaleProof.dominantUnramifiedEtale.{0}
  let t := cmIntegralTraitNormalTorsor_genericComparison hRep hEtale v.1 Kp dualityNaturality
    existence geometry hGen q hRigid hVU
  exact ⟨(etaleAssociatedFunctor _ T).obj M, etaleAssociated_isFiniteLocallyConstant T hT M,
    etaleAssociated_nsmul_id_eq_zero T M a hAnn,
    ⟨etaleAssociatedInverseImageIso _ genericInclusion T hT τ.val τ.property t M⟩⟩

include hEtale in
private theorem cmIntegralTrait_coefficientStage (r : ℕᵒᵖ) :
    ∃ N : ModuleSheaf ((models).obj U).left R, IsFiniteLocallyConstantEtaleSheaf N ∧
      (m ^ r.unop) • 𝟙 N = 0 ∧ Nonempty ((inverseImage genericInclusion R).obj N ≅ (system).obj r) := by
  let V := cmHarrisTameCoefficientLevel Kp ρ ℓ U m hm r.unop
  let Y := cmHarrisCoefficientLevel D ρ ℓ.1 (wide U) m hm r.unop
  let M := (cmHarrisCoefficientDiagram D ρ ℓ.1 (wide U) m hm).action r
  have : Finite M.V := cmHarrisCoefficientDiagram_finite D ρ ℓ.1 (wide U) m hm r
  have hAnn : (m ^ r.unop) • 𝟙 M.V = 0 :=
    Langlands.Coefficients.AdicSystem.powerReduction_nsmul_id_eq_zero
      (harrisCoefficientScalarIdeal K ℓ.1 m) m (Ideal.mem_span_singleton_self _) r.unop _
  exact cmIntegralTrait_associatedStage hRep hEtale v Kp dualityNaturality existence geometry
    hGen q hRigid ℓ U V Y (cmHarrisTameCoefficientLevel_product Kp ρ ℓ U m hm r.unop)
    (cmHarrisTameCoefficientLevel_le Kp ρ ℓ U m hm r.unop)
    (cmHarrisCoefficientLevel_le D ρ ℓ.1 (wide U) m hm r.unop) M _ hAnn

/-- The actual prime-local PEL scheme at a small tame level carries the full
Harris coefficient system over the conjugated trait. -/
def cmIntegralTraitCoefficientModel
    (hProper : IntegralDivisionProperStatement Dat P hAway compatibility) (hdiv : D.IsDivision)
    (hℓ : ℓ.1 ≠ rationalPrimePlace p) : CMHarrisCoefficientModel v.1 levelOver system := by
  let pGeneric : IsPullback genericInclusion (levelOver).hom ((models).obj U).hom
      (Spec.map (CommRingCat.ofHom (algebraMap (CMIntegralTraitRing v.1) F))) :=
    cmIntegralTraitGenericInclusion_isPullback hRep v.1 Kp dualityNaturality existence geometry hGen q U
  let f := ((models).obj U).hom
  letI sm : Smooth f := cmIntegralTraitTower_smooth hRep v.1 U
  haveI : IsOpenImmersion genericInclusion :=
    isOpenImmersion_of_isPullback_trait (O := CMIntegralTraitRing v.1) (K := F) f pGeneric
  haveI : IsLocallyNoetherian ((models).obj U).left := isLocallyNoetherian_of_smooth_trait f
  let normal := hasNormalStalks_of_smooth_trait f
  let dense := TraitModel.dense_range_of_isPullback pGeneric
  let schemesAt r := Classical.choose (cmIntegralTrait_coefficientStage ρ hRep hEtale v Kp dualityNaturality
    existence geometry hGen q hRigid ℓ U r)
  let hAt r := Classical.choose_spec (cmIntegralTrait_coefficientStage ρ hRep hEtale v Kp dualityNaturality
    existence geometry hGen q hRigid ℓ U r)
  let cmp r := (hAt r).2.2.some
  exact ⟨(models).obj U, genericInclusion, sm, cmIntegralTraitTower_proper hRep v.1 hProper hdiv U, pGeneric,
    finiteLocallyConstantDiagramExtension normal genericInclusion dense system schemesAt (fun r => (hAt r).1) cmp,
    fun r => (hAt r).1, fun r => m ^ r.unop, fun r => (hAt r).2.1,
    fun r => Global.natCast_pow_not_mem_of_liesOver hℓ (harrisCoefficientPrime_prime ℓ.1)
      (harrisCoefficientPrime_mem ℓ.1) v.1 v.2 r.unop,
    finiteLocallyConstantDiagramExtensionIso normal genericInclusion dense system schemesAt
      (fun r => (hAt r).1) cmp⟩

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
