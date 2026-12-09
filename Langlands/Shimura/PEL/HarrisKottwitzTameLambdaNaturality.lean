import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaModelComparison
import Langlands.Shimura.PEL.HarrisKottwitzTameCoefficientNaturality
import Langlands.Shimura.Coefficients.EtaleAssociatedScalarTransitions

/-! # Naturality of the integral single-place Harris coefficient comparison -/
noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open ModuleCat NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Cohomology
open Langlands.Cohomology.PowerReductionRefinement
open Langlands.Geometry.EtaleInverseImage Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.Geometry Langlands.Geometry.EtaleCohomologyAction
open Langlands.Geometry.EtaleDerivedSections
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.KottwitzPointCount Langlands.Shimura.KottwitzUnramified
open scoped ChangeOfRings Pointwise TensorProduct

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

variable (lam : FinitePlacesAbove K ℓ.1)
variable (hProper : IntegralDivisionProperStatement Dat P hAway compatibility)
variable (hdiv : D.IsDivision) (hℓ : ℓ.1 ≠ rationalPrimePlace p)

private local instance (u : FinitePlacesAbove F (rationalPrimePlace p)) :
    u.1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := u.2
private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "Oλ" => CoefficientIntegers lam.1
local notation "𝔪" => IsLocalRing.maximalIdeal Oλ
local notation "ev" =>
  Pi.evalRingHom (fun l : FinitePlacesAbove K ℓ.1 => CoefficientIntegers l.1) lam
local notation "X" u:arg => ((cmIntegralTraitTower hRep (u).1).obj U).left
local notation "k+" i:arg => (Opposite.unop i + 1)
local notation "chosen" u:arg => cmIntegralTraitCoefficientModel ρ hRep hEtale u Kp dualityNaturality
  existence geometry hGen q hRigid ℓ U hProper hdiv hℓ
local notation "m" => harrisCoefficientPrime ℓ.1
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ.1
local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ.1
local notation "wide" => Kp.smallProductLevelFunctor.obj U
local notation "Eλ" => sheafExtendScalars ev (X v)
local notation "ext" => ModuleCat.extendScalars.{0, 0, 0} ev
local notation "shift" => cmGeometricExponentShift 1
local notation "fullLevel" k:arg => cmHarrisTameCoefficientLevel Kp ρ ℓ U m hm k

private local instance (k : ℕ) :
    ((fullLevel k).obj.subgroup.subgroupOf U.obj.subgroup).Normal :=
  cmHarrisTameCoefficientLevel_normal Kp ρ ℓ U m hm k

local notation "fullModules" =>
  (EquivariantDiagram.groupRestriction (ModuleCat.{0} Rcoeff)
    (cmHarrisTameFullCoefficientGroupComparison Kp U ρ ℓ)).obj
      (cmHarrisCoefficientDiagram D ρ ℓ.1 (wide) m hm)
local notation "projGroups" => cmHarrisTameLambdaResidualProjection Kp U ρ ℓ lam
local notation "localModules" => congruenceCoefficientDiagram 𝔪
  (cmHarrisTameLambdaLatticeAction Kp U ρ ℓ lam)
local notation "restrictedModules" =>
  (EquivariantDiagram.groupRestriction (ModuleCat.{0} Oλ) projGroups).obj (localModules)
local notation "extendedModules" => (EquivariantDiagram.mapFunctor (ext)).obj (fullModules)

/-- The projections from the scalar-extended full torsion modules to the
single-place reductions form a morphism over the full tame groups. -/
private def lambdaStageQuotient {π : Oλ} (hπ : Irreducible π) :
    extendedModules ⟶ restrictedModules where
  hom :=
    { app i := (cmHarrisTameLambdaStageQuotient Kp U ρ ℓ lam hπ i.unop).hom
      naturality {i j} f := by
        change (ext).map ((fullModules).obj.map f) ≫
            (cmHarrisTameLambdaStageQuotient Kp U ρ ℓ lam hπ j.unop).hom =
          (cmHarrisTameLambdaStageQuotient Kp U ρ ℓ lam hπ i.unop).hom ≫ (localModules).obj.map f
        apply ExtendScalars.hom_ext
        intro x
        simp only [ModuleCat.comp_apply, ExtendScalars.map_tmul]
        change (cmHarrisTameLambdaStageQuotient Kp U ρ ℓ lam hπ j.unop).hom
            ((1 : Oλ) ⊗ₜ[Rcoeff, ev] ((fullModules).obj.map f) x) =
          ((localModules).obj.map f) ((cmHarrisTameLambdaStageQuotient Kp U ρ ℓ lam hπ i.unop).hom
            ((1 : Oλ) ⊗ₜ[Rcoeff, ev] x))
        rw [cmHarrisTameLambdaStageQuotient_one_tmul, cmHarrisTameLambdaStageQuotient_one_tmul]
        exact cmHarrisTameLambdaReduction_transition Kp U ρ ℓ lam (leOfHom f.unop) x }
  comm i g := (cmHarrisTameLambdaStageQuotient Kp U ρ ℓ lam hπ i.unop).comm g

local notation "fullCovers" => cmIntegralTraitFullCoefficientCovers Kp hRep hEtale v.1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ
local notation "localCovers" => cmIntegralTraitLambdaCovers Kp hRep hEtale v.1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam
local notation "hFull" => fun i => cmIntegralTraitFullCoefficientTorsor_isFiniteGeometricTorsor
  Kp hRep hEtale v.1 dualityNaturality existence geometry hGen q hRigid U ρ ℓ (Opposite.unop i)
local notation "hLocal" => cmIntegralTraitLambdaCovers_isFiniteGeometricTorsor Kp hRep hEtale v.1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam
local notation "coverProj" => cmIntegralTraitFullCoefficientCoverProjection Kp hRep hEtale v.1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam
local notation "fullToLocal" =>
  (etaleAssociatedVaryingGroupCoverIso (X v) Oλ projGroups fullCovers localCovers coverProj
    hFull hLocal).app (localModules)
local notation "localSystem" => etaleAssociatedVaryingSystem (X v) localCovers hLocal (localModules)
local notation "restrictedSystem" => etaleAssociatedVaryingSystem (X v) fullCovers hFull
  (restrictedModules)
local notation "chosenFull" => cmIntegralTraitTameCoefficientSystemIso Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ hProper hdiv hℓ
local notation "stageIso" hπ:arg i:arg => cmIntegralTraitTameLambdaModelIso Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ i
local notation "cokProj" π:arg i:arg => cmHarrisUniformizerProjection lam π (chosen v).coefficients i
local notation "uniformizer" π:arg => cmHarrisUniformizerReduction lam π (chosen v).coefficients

private def fullToRestricted {π : Oλ} (hπ : Irreducible π) :
    (chosen v).coefficients ⋙ (Eλ) ⟶ restrictedSystem :=
  Functor.whiskerRight (chosenFull).hom (Eλ) ≫
    constantAssociatedExtendScalarsVaryingComparison ev (X v) fullCovers hFull (fullModules) ≫
    (etaleAssociatedVaryingSystemFunctor (X v) fullCovers hFull).map
      (lambdaStageQuotient Kp U ρ ℓ lam hπ)

local notation "projection" hπ:arg =>
  fullToRestricted Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid
    U ρ ℓ lam hProper hdiv hℓ hπ

/-- The positive-exponent single-place coefficient diagram on the integral trait. -/
def cmIntegralTraitTameLambdaSystem : ℕᵒᵖ ⥤ ModuleSheaf (X v) Oλ := shift ⋙ localSystem

private theorem fullToRestricted_app {π : Oλ} (hπ : Irreducible π) (i : ℕᵒᵖ) :
    cokProj π i ≫ (stageIso hπ i).hom ≫ (fullToLocal).hom.app ((shift).obj i) =
      (projection hπ).app ((shift).obj i) := by
  exact cmIntegralTraitTameLambdaModelIso_projection Kp hRep hEtale v dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ i

/-- The stage comparisons with the actual single-place covers identify the
uniformizer reduction and the single-place associated sheaf as inverse systems. -/
def cmIntegralTraitTameLambdaSystemIso {π : Oλ} (hπ : Irreducible π) :
    uniformizer π ≅ cmIntegralTraitTameLambdaSystem Kp hRep hEtale v dualityNaturality existence
      geometry hGen q hRigid U ρ ℓ lam :=
  NatIso.ofComponents (fun i => stageIso hπ i) (by
    intro i j f
    let g := (shift).map f
    let p := projection hπ
    let u := uniformizer π
    let L := (chosen v).coefficients ⋙ (Eλ)
    let c := (fullToLocal).hom
    change u.map f ≫ (stageIso hπ j).hom = (stageIso hπ i).hom ≫ (localSystem).map g
    apply (cancel_epi (cokProj π i)).1
    apply (Iso.cancel_iso_hom_right _ _ ((fullToLocal).app ((shift).obj j))).1
    have hProj : L.map g ≫ cokProj π j = cokProj π i ≫ u.map f :=
      (refinedPowerProjection π L).naturality g
    have hi : cokProj π i ≫ (stageIso hπ i).hom ≫ c.app ((shift).obj i) = p.app ((shift).obj i) :=
      fullToRestricted_app Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid
        U ρ ℓ lam hProper hdiv hℓ hπ i
    have hj : cokProj π j ≫ (stageIso hπ j).hom ≫ c.app ((shift).obj j) = p.app ((shift).obj j) :=
      fullToRestricted_app Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid
        U ρ ℓ lam hProper hdiv hℓ hπ j
    have hc : (localSystem).map g ≫ c.app ((shift).obj j) =
      c.app ((shift).obj i) ≫ (restrictedSystem).map g := c.naturality g
    simp only [Category.assoc]
    change cokProj π i ≫ u.map f ≫ (stageIso hπ j).hom ≫ c.app ((shift).obj j) =
      cokProj π i ≫ (stageIso hπ i).hom ≫ (localSystem).map g ≫ c.app ((shift).obj j)
    rw [← reassoc_of% hProj, hj, hc, ← Category.assoc (stageIso hπ i).hom,
      ← Category.assoc (cokProj π i), hi]
    exact p.naturality g)

@[simp] theorem cmIntegralTraitTameLambdaSystemIso_hom_app {π : Oλ} (hπ : Irreducible π)
    (i : ℕᵒᵖ) :
    (cmIntegralTraitTameLambdaSystemIso Kp hRep hEtale v dualityNaturality existence geometry
      hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ).hom.app i = (stageIso hπ i).hom := rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
