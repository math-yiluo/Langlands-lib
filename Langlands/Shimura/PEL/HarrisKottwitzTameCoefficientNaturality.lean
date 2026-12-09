import Batteries.Tactic.OpenPrivate
import Langlands.Shimura.Coefficients.EtaleInverseImageGroupCoverChange
import Langlands.Shimura.Coefficients.VaryingSystemCoverChange
import Langlands.Shimura.PEL.HarrisKottwitzTameCoefficientGenericCovers
import Langlands.Shimura.PEL.HarrisKottwitzTameCoefficientModelComparison

/-! # Naturality of the full Harris coefficient model comparison -/
noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open ModuleCat NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Cohomology
open Langlands.Geometry.EtaleInverseImage Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.Geometry Langlands.Geometry.EtaleCohomologyAction
open Langlands.Geometry.EtaleDerivedSections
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

open private tameStageGenericIso from Langlands.Shimura.PEL.HarrisKottwitzTameCoefficientModelComparison
open private stageGenericCoverMap from Langlands.Shimura.PEL.HarrisKottwitzTameCoefficientGenericCovers

local notation "genericMap" => cmIntegralTraitFullGenericCoverComparison Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ
local notation "fullModules" => (EquivariantDiagram.groupRestriction (ModuleCat.{0} R) φ).obj
  coefficientDiagram

private theorem fullCovers_isTorsor (i : ℕᵒᵖ) : IsFiniteGeometricTorsor X ((covers).action i) :=
  cmIntegralTraitFullCoefficientTorsor_isFiniteGeometricTorsor Kp hRep hEtale v.1 dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ i.unop

private theorem rationalCovers_isTorsor (i : ℕᵒᵖ) :
    IsFiniteGeometricTorsor (Y).left ((genericCovers).action i) :=
  cmHarrisCoefficientEtaleDiagram_isFiniteGeometricTorsor D C P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q (wide U)
    ρ ℓ.1 m hm existence geometry (hRigid (wide U)) i

private theorem restrictedCovers_isTorsor (i : ℕᵒᵖ) :
    IsFiniteGeometricTorsor (Y).left ((restrictedCovers).action i) := by
  obtain ⟨hFin, hMap, hSurj, hFree⟩ := rationalCovers_isTorsor Kp (P := P) dualityNaturality existence
    geometry q hRigid U ρ ℓ i
  let e := cmHarrisTameFullResidualEquiv Kp U ρ ℓ i.unop
  refine ⟨Finite.of_injective e e.injective, hMap, hSurj, ?_⟩
  intro Ω _ _ a b hab
  obtain ⟨g, hg, hUnique⟩ := hFree Ω a b hab
  refine ⟨e.symm g, ?_, fun k hk =>
    e.injective ((hUnique (e k) hk).trans (e.apply_symm_apply g).symm)⟩
  change a ≫ (((genericCovers).action i).ρ (e (e.symm g))).asHom.left = b
  rw [e.apply_symm_apply]
  exact hg

local notation "hFull" => fullCovers_isTorsor Kp hRep hEtale v dualityNaturality existence
  geometry hGen q hRigid U ρ ℓ
local notation "hRational" => rationalCovers_isTorsor Kp (P := P) dualityNaturality existence
  geometry q hRigid U ρ ℓ
local notation "hRestricted" => restrictedCovers_isTorsor Kp (P := P) dualityNaturality existence
  geometry q hRigid U ρ ℓ
local notation "hPulled" => etaleTorsorDiagramPullback_isFiniteGeometricTorsor j groups covers hFull

/-- The full integral tame coefficient system built from the full cover and
module diagrams. -/
def cmIntegralTraitFullTameCoefficientSystem : ℕᵒᵖ ⥤ ModuleSheaf X R :=
  etaleAssociatedVaryingSystem X covers hFull fullModules

local notation "explicitSystem" => cmIntegralTraitFullTameCoefficientSystem Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ
local notation "restrictedSystem" => etaleAssociatedVaryingSystem (Y).left restrictedCovers
  hRestricted fullModules

private def rationalGroupComparison : system ≅ restrictedSystem :=
  (etaleAssociatedVaryingGroupCoverIso (Y).left R φ restrictedCovers genericCovers
    (𝟙 restrictedCovers) hRestricted hRational).app coefficientDiagram

private def genericRestrictionComparison : explicitSystem ⋙ inverseImage j R ⟶ restrictedSystem :=
  (etaleAssociatedVaryingSystemInverseImage j R covers hFull).hom.app fullModules ≫
    (etaleAssociatedVaryingSystemCoverChange (Y).left R hRestricted hPulled genericMap).app fullModules

private theorem inverseImageStageComparison {X₀ Y₀ : Scheme.{0}} (f : Y₀ ⟶ X₀)
    {R₀ : Type} [CommRing R₀] {G H : Type} [Group G] [Group H] (e : H →* G)
    (T : Action X₀.Etale G) (S : Action X₀.Etale H) (B : Action Y₀.Etale G)
    (hT : IsFiniteGeometricTorsor X₀ T) (hB : IsFiniteGeometricTorsor Y₀ B)
    (a : S ⟶ (Action.res X₀.Etale e).obj T)
    (b : B ⟶ (etaleTorsorPullbackFunctor f G).obj T)
    (c : (Action.res Y₀.Etale e).obj B ⟶ (etaleTorsorPullbackFunctor f H).obj S)
    (hCover : c.hom ≫ ((etaleTorsorPullbackFunctor f H).map a).hom = b.hom)
    (M : Action (ModuleCat.{0} R₀) G)
    [IsIso (etaleCrossCoverMap X₀ e a (𝟙 ((Action.res (ModuleCat.{0} R₀) e).obj M)))] :
    ((inverseImage f R₀).mapIso (asIso (etaleCrossCoverMap X₀ e a
        (𝟙 ((Action.res (ModuleCat.{0} R₀) e).obj M))))).inv ≫
        (etaleAssociatedInverseImageIso R₀ f T hT B hB b M).hom ≫
        etaleCrossCoverMap Y₀ e (𝟙 ((Action.res Y₀.Etale e).obj B))
          (𝟙 ((Action.res (ModuleCat.{0} R₀) e).obj M)) =
      (inverseImageConstantAssociatedMap f R₀ S).app ((Action.res (ModuleCat.{0} R₀) e).obj M) ≫
        etaleCrossCoverMap Y₀ (MonoidHom.id H) (resIdHom c)
          (𝟙 ((Action.res (ModuleCat.{0} R₀) e).obj M)) := by
  let N := (Action.res (ModuleCat.{0} R₀) e).obj M
  let J := Y₀.smallEtaleTopology
  let s := (inverseImage f R₀).mapIso (asIso (etaleCrossCoverMap X₀ e a (𝟙 N)))
  apply (cancel_epi s.hom).1
  change s.hom ≫ s.inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]
  change ((inverseImageConstantAssociatedMap f R₀ T).app M ≫
    etaleCrossCoverMap Y₀ (MonoidHom.id G) (resIdHom b) (𝟙 M)) ≫ _ =
      (inverseImage f R₀).map (etaleCrossCoverMap X₀ e a (𝟙 N)) ≫ _
  rw [Category.assoc]
  erw [inverseImageConstantAssociatedMap_crossCover_assoc f R₀ T e a (𝟙 N)]
  apply congrArg ((inverseImageConstantAssociatedMap f R₀ T).app M ≫ ·)
  let restrictedB := (Action.res Y₀.Etale e).obj B
  let pulledA : (etaleTorsorPullbackFunctor f H).obj S ⟶
      (Action.res Y₀.Etale e).obj ((etaleTorsorPullbackFunctor f G).obj T) :=
    (etaleTorsorPullbackFunctor f H).map a
  let C := (constantSheaf J (ModuleCat.{0} R₀)).obj M.V
  let incT := etaleAssociatedInclusion Y₀ ((etaleTorsorPullbackFunctor f G).obj T) M
  let incS := etaleAssociatedInclusion Y₀ ((etaleTorsorPullbackFunctor f H).obj S) N
  let incB := etaleAssociatedInclusion Y₀ B M
  let incRestrictedB := etaleAssociatedInclusion Y₀ restrictedB N
  let alongB := etaleCrossCoverMap Y₀ (MonoidHom.id G) (resIdHom b) (𝟙 M)
  let restrictB := etaleCrossCoverMap Y₀ e (𝟙 restrictedB) (𝟙 N)
  let alongA := etaleCrossCoverMap Y₀ e pulledA (𝟙 N)
  let alongC := etaleCrossCoverMap Y₀ (MonoidHom.id H) (resIdHom c) (M := N) (𝟙 N)
  have hb : alongB ≫ incB = incT ≫ coverPullback J b.hom C :=
    etaleCrossCoverMap_identity_inclusion Y₀ R₀ (MonoidHom.id G) (resIdHom b) M
  have hRestrict : restrictB ≫ incRestrictedB = incB :=
    (etaleCrossCoverMap_identity_inclusion Y₀ R₀ e (𝟙 restrictedB) M).trans
      ((congrArg (incB ≫ ·) (coverPullback_id J B.V C)).trans (Category.comp_id _))
  have ha : alongA ≫ incS = incT ≫ coverPullback J pulledA.hom C :=
    etaleCrossCoverMap_identity_inclusion Y₀ R₀ e pulledA M
  have hc : alongC ≫ incRestrictedB = incS ≫ coverPullback J c.hom C :=
    etaleCrossCoverMap_identity_inclusion Y₀ R₀ (MonoidHom.id H) (resIdHom c) N
  apply (cancel_mono incRestrictedB).1
  change (alongB ≫ restrictB) ≫ incRestrictedB = (alongA ≫ alongC) ≫ incRestrictedB
  rw [Category.assoc alongB, hRestrict, hb, Category.assoc alongA, hc,
    ← Category.assoc alongA, ha, Category.assoc incT, ← coverPullback_comp]
  exact congrArg (fun k => incT ≫ coverPullback J k C) hCover.symm

omit [Module.Finite ℚ A] in
private theorem tameStageGenericIso_coverComparison {V : SmallTameLevel D p}
    [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal] (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (Z : SmallCMLevel D) (hVZ : wide V = Z) (hZU : Z.obj.subgroup ≤ (wide U).obj.subgroup)
    [(Z.obj.subgroup.subgroupOf (wide U).obj.subgroup).Normal]
    (M : Action (ModuleCat.{0} R) (SmallCMResidualGroup D (wide U) Z)) :
    let e := (cmTameResidualEquiv (U := U) (V := V) Kp).trans
      (QuotientGroup.quotientMulEquivOfEq (congrArg
        (fun T : SmallCMLevel D => T.obj.subgroup.subgroupOf (wide U).obj.subgroup) hVZ))
    let S := cmIntegralTraitTameTorsor Kp hRep hEtale v.1 dualityNaturality existence geometry
      hGen q hRigid hVU
    let B := (genericCover Z hZU).val
    let N := (Action.res (ModuleCat.{0} R) e.toMonoidHom).obj M
    (tameStageGenericIso Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid U ℓ
      hVU Z hVZ hZU M).hom ≫
        etaleCrossCoverMap (Y).left e.toMonoidHom
          (𝟙 ((Action.res (Y).left.Etale e.toMonoidHom).obj B)) (𝟙 N) =
      (inverseImageConstantAssociatedMap j R S).app N ≫
        etaleCrossCoverMap (Y).left (MonoidHom.id _)
          (resIdHom (stageGenericCoverMap Kp hRep hEtale v dualityNaturality existence
            geometry hGen q hRigid U hVU Z hVZ hZU)) (𝟙 N) := by
  subst Z
  let e := cmTameResidualEquiv (U := U) (V := V) Kp
  let hKernel :
      (wide V).obj.subgroup.subgroupOf (wide U).obj.subgroup =
        (wide V).obj.subgroup.subgroupOf (wide U).obj.subgroup := rfl
  let e' := (e.trans (QuotientGroup.quotientMulEquivOfEq hKernel)).toMonoidHom
  have he (g : U.obj.subgroup ⧸ (V.obj.subgroup.subgroupOf U.obj.subgroup)) : e' g = e g := by
    change QuotientGroup.quotientMulEquivOfEq hKernel (e g) = e g
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (e g)
    rw [← hx, QuotientGroup.quotientMulEquivOfEq_mk]
  let T := cmIntegralTraitNormalTorsor hRep hEtale v.1 Kp dualityNaturality existence geometry
    hGen q hRigid hVU
  let S := cmIntegralTraitTameTorsor Kp hRep hEtale v.1 dualityNaturality existence geometry
    hGen q hRigid hVU
  let B := (genericCover (wide V) hZU).val
  let a : S ⟶ (Action.res (X).Etale e').obj T :=
    { hom := 𝟙 T.V
      comm := fun g => by
        change (T.ρ (e g)).asHom ≫ 𝟙 _ = 𝟙 _ ≫ (T.ρ (e' g)).asHom
        rw [Category.comp_id, Category.id_comp, he] }
  let b := cmIntegralTraitNormalTorsor_genericComparison hRep hEtale v.1 Kp dualityNaturality
    existence geometry hGen q hRigid hVU
  let c := stageGenericCoverMap Kp hRep hEtale v dualityNaturality existence geometry hGen q
    hRigid U hVU (wide V) rfl hZU
  have hc : c.hom ≫ ((etaleTorsorPullbackFunctor j _).map a).hom = b.hom := by
    change b.hom ≫ (etaleObjectPullback j).map (𝟙 T.V) = b.hom
    rw [(etaleObjectPullback j).map_id]
    exact Category.comp_id _
  let hT := cmIntegralTraitNormalTorsor_isFiniteGeometricTorsor hRep hEtale v.1 Kp dualityNaturality
    existence geometry hGen q hRigid hVU
  let hS := cmIntegralTraitTameTorsor_isFiniteGeometricTorsor Kp hRep hEtale v.1 dualityNaturality
    existence geometry hGen q hRigid hVU
  letI : IsIso (etaleCrossCoverMap X e' a (𝟙 ((Action.res (ModuleCat.{0} R) e').obj M))) :=
    etaleAssociatedCoverComparison X _ _ T S hT hS e' a R M
  unfold tameStageGenericIso
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  exact inverseImageStageComparison j e' T S B hT (genericCover (wide V) hZU).property a b c hc M

local notation "genericAt" i:arg => cmIntegralTraitTameCoefficientGenericIso Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ (unop i)
local notation "norm" => rationalGroupComparison Kp (P := P) dualityNaturality existence geometry q hRigid
  U ρ ℓ
local notation "comparison" => genericRestrictionComparison Kp hRep hEtale v dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ

private theorem genericRestrictionComparison_app (i : ℕᵒᵖ) :
    (comparison).app i = (genericAt i).hom ≫ (norm).hom.app i :=
  (tameStageGenericIso_coverComparison Kp hRep hEtale v dualityNaturality existence geometry
    hGen q hRigid U ℓ (fullLe i.unop) (genericLevel i) (productLevel i) (genericLe i)
    ((coefficientDiagram).action i)).symm

private def genericSystemIso : explicitSystem ⋙ inverseImage j R ≅ system :=
  NatIso.ofComponents (fun i => genericAt i) (by
    intro i k f
    let A := explicitSystem ⋙ inverseImage j R
    let B := system
    let N := norm
    let t := comparison
    have hAt (r : ℕᵒᵖ) : t.app r = (genericAt r).hom ≫ (N.app r).hom :=
      genericRestrictionComparison_app Kp hRep hEtale v dualityNaturality existence geometry
        hGen q hRigid U ρ ℓ r
    have hNat : B.map f ≫ (N.app k).hom = (N.app i).hom ≫ (restrictedSystem).map f :=
      N.hom.naturality f
    apply (cancel_mono (N.app k).hom).1
    calc
      (A.map f ≫ (genericAt k).hom) ≫ (N.app k).hom = A.map f ≫ t.app k :=
        (Category.assoc _ _ _).trans (congrArg (A.map f ≫ ·) (hAt k).symm)
      _ = t.app i ≫ (restrictedSystem).map f := t.naturality f
      _ = ((genericAt i).hom ≫ (N.app i).hom) ≫ (restrictedSystem).map f :=
        congrArg (· ≫ (restrictedSystem).map f) (hAt i)
      _ = ((genericAt i).hom ≫ B.map f) ≫ (N.app k).hom :=
        (Category.assoc _ _ _).trans
          ((congrArg ((genericAt i).hom ≫ ·) hNat.symm).trans (Category.assoc _ _ _).symm))

variable (hProper : IntegralDivisionProperStatement Dat P hAway compatibility)
variable (hdiv : D.IsDivision) (hℓ : ℓ.1 ≠ rationalPrimePlace p)

local notation "chosen" => cmIntegralTraitCoefficientModel ρ hRep hEtale v Kp dualityNaturality
  existence geometry hGen q hRigid ℓ U hProper hdiv hℓ
local notation "stageIso" i:arg => cmIntegralTraitTameCoefficientModelIso Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ hProper hdiv hℓ (unop i)
local notation "genericIso" => genericSystemIso Kp hRep hEtale v dualityNaturality existence
  geometry hGen q hRigid U ρ ℓ

/-- The chosen integral model is isomorphic as an inverse system to the
associated sheaf system of the full tame coefficient covers. -/
def cmIntegralTraitTameCoefficientSystemIso : (chosen).coefficients ≅ explicitSystem :=
  NatIso.ofComponents (fun i => stageIso i) (by
    intro i k f
    letI := cmIntegralTraitTower_smooth hRep v.1 U
    letI : Finite (fullStage k.unop).V :=
      cmHarrisCoefficientDiagram_finite D ρ ℓ.1 (wide U) m hm k
    have hExplicit : IsFiniteLocallyConstantEtaleSheaf ((explicitSystem).obj k) :=
      etaleAssociated_isFiniteLocallyConstant (fullTorsor k.unop) (hFull k) (fullStage k.unop)
    apply (inverseImage_map_bijective_of_smoothTrait (Y).hom ((models).obj U).hom j
      (chosen).genericPullback (F := (chosen).coefficients.obj i) hExplicit).injective
    rw [(inverseImage j R).map_comp, (inverseImage j R).map_comp]
    let H := inverseImage j R
    let A := (chosen).coefficients ⋙ H
    let B := explicitSystem ⋙ H
    let N := genericIso
    let t := (chosen).genericComparison.hom
    have hAt (r : ℕᵒᵖ) :
        H.map (stageIso r).hom ≫ (N.app r).hom = t.app r :=
      cmIntegralTraitTameCoefficientModelIso_generic Kp hRep hEtale v dualityNaturality
        existence geometry hGen q hRigid U ρ ℓ hProper hdiv hℓ r.unop
    have hNat : B.map f ≫ (N.app k).hom = (N.app i).hom ≫ (system).map f :=
      N.hom.naturality f
    apply (cancel_mono (N.app k).hom).1
    calc
      (A.map f ≫ H.map (stageIso k).hom) ≫ (N.app k).hom = A.map f ≫ t.app k :=
        (Category.assoc _ _ _).trans (congrArg (A.map f ≫ ·) (hAt k))
      _ = t.app i ≫ (system).map f := t.naturality f
      _ = (H.map (stageIso i).hom ≫ (N.app i).hom) ≫ (system).map f :=
        congrArg (· ≫ (system).map f) (hAt i).symm
      _ = (H.map (stageIso i).hom ≫ B.map f) ≫ (N.app k).hom :=
        (Category.assoc _ _ _).trans
          ((congrArg (H.map (stageIso i).hom ≫ ·) hNat.symm).trans (Category.assoc _ _ _).symm))

/-- The inverse-system comparison uses the characterized integral comparison
at each coefficient level. -/
@[simp] theorem cmIntegralTraitTameCoefficientSystemIso_hom_app (i : ℕᵒᵖ) :
    (cmIntegralTraitTameCoefficientSystemIso Kp hRep hEtale v dualityNaturality existence geometry
      hGen q hRigid U ρ ℓ hProper hdiv hℓ).hom.app i = (stageIso i).hom :=
  rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
