import Langlands.Shimura.Coefficients.EtaleTorsorPullbackCoherence
import Langlands.Shimura.PEL.HarrisKottwitzTameCoefficientCovers
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientSchemes

/-! # Generic restriction of the full tame coefficient tower -/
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
local notation "level" k:arg => cmHarrisTameCoefficientLevel Kp ρ ℓ U m hm k
local notation "fullLe" k:arg => cmHarrisTameCoefficientLevel_le Kp ρ ℓ U m hm k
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

local notation "schemes" => cmSchemeTower D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q
local notation "genericInclusion" V:arg => cmIntegralTraitGenericInclusion hRep v.1 Kp
  dualityNaturality existence geometry hGen q V
local notation "genericLevel" i:arg => cmHarrisCoefficientLevel D ρ ℓ.1 (wide U) m hm (unop i)
local notation "genericLe" i:arg => cmHarrisCoefficientLevel_le D ρ ℓ.1 (wide U) m hm (unop i)
local notation "productLevel" i:arg => cmHarrisTameCoefficientLevel_product Kp ρ ℓ U m hm (unop i)
local notation "groups" => cmHarrisTameFullCoefficientGroups Kp U ρ ℓ
local notation "φ" => cmHarrisTameFullCoefficientGroupComparison Kp U ρ ℓ
local notation "covers" => cmIntegralTraitFullCoefficientCovers Kp hRep hEtale v.1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ
local notation "genericCovers" => cmHarrisCoefficientEtaleDiagram D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q (wide U)
  ρ ℓ.1 m hm existence geometry (hRigid (wide U))
local notation "pulledCovers" => (etaleTorsorDiagramPullback j groups).obj covers
local notation "restrictedCovers" => (EquivariantDiagram.groupRestriction (Y).left.Etale φ).obj
  genericCovers

private def stageGenericCoverMap {V : SmallTameLevel D p}
    [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal] (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (Z : SmallCMLevel D) (hVZ : wide V = Z) (hZU : Z.obj.subgroup ≤ (wide U).obj.subgroup)
    [(Z.obj.subgroup.subgroupOf (wide U).obj.subgroup).Normal] :
    let e := (cmTameResidualEquiv (U := U) (V := V) Kp).trans
      (QuotientGroup.quotientMulEquivOfEq (congrArg
        (fun T : SmallCMLevel D => T.obj.subgroup.subgroupOf (wide U).obj.subgroup) hVZ))
    ((Action.res (Y).left.Etale e.toMonoidHom).obj (genericCover Z hZU).val) ⟶
      (etaleTorsorPullbackFunctor j _).obj
        (cmIntegralTraitTameTorsor Kp hRep hEtale v.1 dualityNaturality existence geometry
          hGen q hRigid hVU) := by
  subst Z
  let e := cmTameResidualEquiv (U := U) (V := V) Kp
  let T := cmIntegralTraitNormalTorsor hRep hEtale v.1 Kp dualityNaturality existence geometry
    hGen q hRigid hVU
  let b := cmIntegralTraitNormalTorsor_genericComparison hRep hEtale v.1 Kp dualityNaturality
    existence geometry hGen q hRigid hVU
  refine ⟨b.hom, ?_⟩
  intro g
  have hKernel : (wide V).obj.subgroup.subgroupOf (wide U).obj.subgroup =
      (wide V).obj.subgroup.subgroupOf (wide U).obj.subgroup := rfl
  change ((genericCover (wide V) hZU).val.ρ
      (QuotientGroup.quotientMulEquivOfEq hKernel (e g))).asHom ≫ b.hom =
    b.hom ≫ (((etaleTorsorPullbackFunctor j _).obj T).ρ (e g)).asHom
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (e g)
  rw [← hx, QuotientGroup.quotientMulEquivOfEq_mk]
  exact b.comm _

omit [Module.Finite ℚ A] in
private theorem stageGenericCoverMap_fst {V : SmallTameLevel D p}
    [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal] (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (Z : SmallCMLevel D) (hVZ : wide V = Z) (hZU : Z.obj.subgroup ≤ (wide U).obj.subgroup)
    [(Z.obj.subgroup.subgroupOf (wide U).obj.subgroup).Normal] :
    (stageGenericCoverMap Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid U
      hVU Z hVZ hZU).hom.left ≫
        pullback.fst (cmIntegralTraitTameTorsor Kp hRep hEtale v.1 dualityNaturality existence
          geometry hGen q hRigid hVU).V.hom j =
      (schemes).map (eqToHom hVZ.symm) ≫ genericInclusion V := by
  subst Z
  change pullback.lift (genericInclusion V) _ _ ≫ pullback.fst _ _ = _
  rw [pullback.lift_fst, eqToHom_refl, (schemes).map_id, Category.id_comp]

private def genericCoverComponent (i : ℕᵒᵖ) :
    (restrictedCovers).action i ⟶ (pulledCovers).action i :=
  stageGenericCoverMap Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid U
    (fullLe (unop i)) (genericLevel i) (productLevel i) (genericLe i)

local notation "component" i:arg => genericCoverComponent Kp hRep hEtale v dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ i
local notation "toProduct" i:arg => (eqToHom (productLevel i).symm : genericLevel i ⟶ wide (level (unop i)))

private theorem genericCoverComponent_fst (i : ℕᵒᵖ) :
    (component i).hom.left ≫ pullback.fst ((covers).obj.obj i).hom j =
      (schemes).map (toProduct i) ≫ genericInclusion (level (unop i)) :=
  stageGenericCoverMap_fst Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid U
    (fullLe (unop i)) (genericLevel i) (productLevel i) (genericLe i)

private def tameForget {i k : ℕᵒᵖ} (f : i ⟶ k) : level (unop i) ⟶ level (unop k) :=
  cmSmallTameInclusion (Subgroup.map_mono
    (cmHarrisCoefficientLevel_antitone D ρ ℓ.1 (wide U) m hm (leOfHom f.unop)))

local notation "genericLevels" => cmHarrisCoefficientLevels D ρ ℓ.1 (wide U) m hm

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
private theorem smallCM_eqToHom_element {S T : SmallCMLevel D} (hST : S = T) :
    (eqToHom hST).hom.element = 1 := by
  subst T
  rfl

private theorem genericLevelSquare {i k : ℕᵒᵖ} (f : i ⟶ k) :
    (genericLevels).map f ≫ toProduct k =
      toProduct i ≫ Kp.smallProductLevelFunctor.map (tameForget Kp U ρ ℓ f) := by
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  change 1 * (toProduct k).hom.element = (toProduct i).hom.element *
    (Kp.productLevelFunctor.map (tameForget Kp U ρ ℓ f).hom).element
  rw [smallCM_eqToHom_element, smallCM_eqToHom_element,
    PrimeLocalHyperspecialLevel.productLevelFunctor_map_element]
  change 1 * 1 = 1 * (cmPrimeToSplit D p (Fact.out : p.Prime).ne_zero).symm 1
  rw [map_one]

/-- The generic rational covers, with deck groups written in tame coordinates,
map to the restrictions of the integral tame covers. -/
def cmIntegralTraitFullGenericCoverComparison : restrictedCovers ⟶ pulledCovers where
  hom :=
    { app := fun i => (component i).hom
      naturality := by
        intro i k f
        apply MorphismProperty.Over.Hom.ext
        apply pullback.hom_ext
        · have hi := genericCoverComponent_fst Kp hRep hEtale v dualityNaturality existence
            geometry hGen q hRigid U ρ ℓ i
          have hk := genericCoverComponent_fst Kp hRep hEtale v dualityNaturality existence
            geometry hGen q hRigid U ρ ℓ k
          change (((genericCovers).obj.map f).left ≫ (component k).hom.left) ≫
              pullback.fst ((covers).obj.obj k).hom j =
            ((component i).hom.left ≫ ((etaleObjectPullback j).map ((covers).obj.map f)).left) ≫
              pullback.fst ((covers).obj.obj k).hom j
          simp only [Category.assoc, etaleObjectPullback_map_fst, hk, reassoc_of% hi]
          change (schemes).map ((genericLevels).map f) ≫ (schemes).map (toProduct k) ≫
              genericInclusion (level (unop k)) =
            (schemes).map (toProduct i) ≫ genericInclusion (level (unop i)) ≫
              ((models).map (tameForget Kp U ρ ℓ f)).left
          have h := cmIntegralTraitGenericInclusion_naturality hRep v.1 Kp dualityNaturality
            existence geometry hGen q (tameForget Kp U ρ ℓ f)
          change genericInclusion (level (unop i)) ≫ ((models).map (tameForget Kp U ρ ℓ f)).left =
            (schemes).map (Kp.smallProductLevelFunctor.map (tameForget Kp U ρ ℓ f)) ≫
              genericInclusion (level (unop k)) at h
          rw [h, ← (schemes).map_comp_assoc, ← (schemes).map_comp_assoc,
            genericLevelSquare Kp U ρ ℓ f]
        · change (((genericCovers).obj.map f).left ≫ (component k).hom.left) ≫
              pullback.snd ((covers).obj.obj k).hom j =
            ((component i).hom.left ≫ ((etaleObjectPullback j).map ((covers).obj.map f)).left) ≫
              pullback.snd ((covers).obj.obj k).hom j
          have ws (r : ℕᵒᵖ) : (component r).hom.left ≫
              pullback.snd ((covers).obj.obj r).hom j = ((genericCovers).obj.obj r).hom :=
            (component r).hom.w
          have wf : ((genericCovers).obj.map f).left ≫ ((genericCovers).obj.obj k).hom =
              ((genericCovers).obj.obj i).hom := ((genericCovers).obj.map f).w
          simp only [Category.assoc, etaleObjectPullback_map_snd, ws, wf] }
  comm i g := (component i).comm g

/-- The first coordinate of the generic cover comparison is the original
generic inclusion after expressing the rational level as a product level. -/
@[reassoc] theorem cmIntegralTraitFullGenericCoverComparison_fst (i : ℕᵒᵖ) :
    ((cmIntegralTraitFullGenericCoverComparison Kp hRep hEtale v dualityNaturality
      existence geometry hGen q hRigid U ρ ℓ).hom.app i).left ≫
        pullback.fst ((covers).obj.obj i).hom j =
      (schemes).map (toProduct i) ≫ genericInclusion (level (unop i)) :=
  genericCoverComponent_fst Kp hRep hEtale v dualityNaturality existence geometry
    hGen q hRigid U ρ ℓ i

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
