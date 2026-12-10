import Langlands.Shimura.PEL.HarrisKottwitzTameFullFrameEvaluation
import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaGenericProjection

/-! # Evaluation of the single-place scalar projection in a rational Harris frame -/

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
set_option hygiene false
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
local notation "coefficientDiagram" => cmHarrisCoefficientDiagram D ρ ℓ.1 (wide U) m hm
local notation "covers" => cmIntegralTraitFullCoefficientCovers Kp hRep hEtale v.1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ
local notation "genericCovers" => cmHarrisCoefficientEtaleDiagram D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q (wide U)
  ρ ℓ.1 m hm existence geometry (hRigid (wide U))
local notation "genericMap" => cmIntegralTraitFullGenericCoverComparison Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ

local notation "rationalCover" k:arg => (genericCovers).action (op k)
local notation "rationalAction" k:arg => (coefficientDiagram).action (op k)
local notation "fullCover" k:arg => (covers).action (op k)
local notation "fullAction" k:arg => cmHarrisTameFullStageAction Kp U ρ ℓ k
local notation "genericAt" k:arg => cmIntegralTraitTameCoefficientGenericIso Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ k

variable (lam : FinitePlacesAbove K ℓ.1)
variable (hProper : IntegralDivisionProperStatement Dat P hAway compatibility)
variable (hdiv : D.IsDivision) (hℓ : ℓ.1 ≠ rationalPrimePlace p)

private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "Oλ" => CoefficientIntegers lam.1
local notation "𝔪" => IsLocalRing.maximalIdeal Oλ
local notation "ev" =>
  Pi.evalRingHom (fun l : FinitePlacesAbove K ℓ.1 => CoefficientIntegers l.1) lam
local notation "lambdaCover" k:arg =>
  (cmIntegralTraitLambdaCovers Kp hRep hEtale v.1 dualityNaturality existence geometry hGen q
    hRigid U ρ ℓ lam).action (op k)
local notation "lambdaAction" k:arg =>
  (congruenceCoefficientDiagram 𝔪 (cmHarrisTameLambdaLatticeAction Kp U ρ ℓ lam)).action (op k)
local notation "qFull" hπ:max k:max => cmIntegralTraitTameLambdaExplicitProjection Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hπ k

local notation "projection" hπ:max i:max => cmIntegralTraitTameLambdaGenericProjection Kp hRep
  hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ i

local notation "λmap" k:arg => cmIntegralTraitTameLambdaStageCoverMap Kp hRep hEtale v.1
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam k
local notation "λgroup" k:arg => cmHarrisTameLambdaResidualMap Kp U ρ ℓ lam k
local notation "fullLevel" k:arg => cmHarrisTameCoefficientLevel Kp ρ ℓ U m hm k

private local instance (k : ℕ) :
    ((fullLevel k).obj.subgroup.subgroupOf U.obj.subgroup).Normal :=
  cmHarrisTameCoefficientLevel_normal Kp ρ ℓ U m hm k

local notation "κ" k:arg => (inverseImageConstantAssociatedMap j Oλ (lambdaCover k)).app
  (lambdaAction k)
local notation "E[" S "]" => sheafExtendScalars ev S
local notation "I[" f "]" => inverseImage f R
local notation "J[" f "]" => inverseImage f Oλ
local notation "P[" f "]" => inverseImageScalarProjection ev f

variable {Z : Scheme.{0}} (d : Z ⟶ (Y).left)
variable {Q : Z.Etale}

local notation "blift" k:arg b:arg => cmIntegralTraitFullGenericFrameLift Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ d k b

section Lifts

variable (k : ℕ) (b : Q ⟶ (etaleObjectPullback d).obj (rationalCover k).V)

/-- The projection of a rational full-cover frame to the single-place cover, written as
an iterated pullback through the generic scheme. -/
def cmIntegralTraitTameLambdaGenericFrameLift :
    Q ⟶ (etaleObjectPullback d).obj ((etaleObjectPullback j).obj (lambdaCover k).V) :=
  b ≫ (etaleObjectPullback d).map ((genericMap).hom.app (op k)) ≫
    (etaleObjectPullback d).map ((etaleObjectPullback j).map (λmap k).hom)

private theorem scalarFrame_lift_comp :
    (blift k b ≫ (etaleObjectPullback (d ≫ j)).map (λmap k).hom) ≫
        etaleTorsorPullbackCompMap j d (lambdaCover k) =
      cmIntegralTraitTameLambdaGenericFrameLift Kp hRep hEtale v dualityNaturality
        existence geometry hGen q hRigid U ρ ℓ lam d k b := by
  let e := etaleObjectPullbackComp j d
  let a := (λmap k).hom
  have hn := e.hom.naturality a
  change (etaleObjectPullback (d ≫ j)).map a ≫ e.hom.app (lambdaCover k).V =
      e.hom.app (fullCover k).V ≫ (etaleObjectPullback d).map ((etaleObjectPullback j).map a) at hn
  change (blift k b ≫ (etaleObjectPullback (d ≫ j)).map a) ≫ e.hom.app (lambdaCover k).V = _
  rw [Category.assoc, hn]
  unfold cmIntegralTraitFullGenericFrameLift cmIntegralTraitTameLambdaGenericFrameLift
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, e]
  rfl

end Lifts

local notation "λlift" k:arg b:arg => cmIntegralTraitTameLambdaGenericFrameLift Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam d k b

private local instance : Etale j := by
  have : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (cmIntegralTraitGenericInclusion_isPullback hRep v.1 Kp dualityNaturality
        existence geometry hGen q U).flip
      (isOpenImmersion_valuationSubringAtPrime_generic F v.1)
  infer_instance

variable (i : ℕᵒᵖ) (b : Q ⟶ (etaleObjectPullback d).obj (rationalCover (i.unop + 1)).V)

local notation "k" => i.unop + 1
local notation "res" => ModuleCat.restrictScalars.{0} ev
local notation "Const" => constantSheaf Z.smallEtaleTopology (ModuleCat.{0} R)
local notation "η" => sheafExtensionUnit ev Z
local notation "γ" => constantRestrictScalarsIso Z.smallEtaleTopology ev
local notation "rationalSheaf" =>
  (etaleAssociatedFunctor (Y).left (rationalCover k)).obj (rationalAction k)
local notation "λgeneric" => (etaleTorsorPullbackFunctor j _).obj (lambdaCover k)
local notation "λeval" => ((J[d]).map (κ k)).hom.app (op Q) ≫
  inverseImageAssociatedSectionEvaluation d λgeneric (lambdaAction k) (λlift k b)
local notation "quotient" hπ:max => cmHarrisTameLambdaStageQuotient Kp U ρ ℓ lam hπ k
local notation "adjoint" hπ:max => (ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} ev).homEquiv
  (fullAction k).V (lambdaAction k).V (quotient hπ).hom

private theorem scalarFrame_evaluation_of_lift_eq
    {S : Type} [CommRing S] {G : Type} [Group G]
    {X₀ Y₀ Z₀ : Scheme.{0}} (f : Y₀ ⟶ X₀) (g : Z₀ ⟶ Y₀)
    (V : Action X₀.Etale G) (M : Action (ModuleCat.{0} S) G) {Q₀ : Z₀.Etale}
    (a : Q₀ ⟶ (etaleObjectPullback (g ≫ f)).obj V.V)
    (a' : Q₀ ⟶ (etaleObjectPullback g).obj ((etaleObjectPullback f).obj V.V))
    (ha : a ≫ etaleTorsorPullbackCompMap f g V = a') :
    ((inverseImage g S).map ((inverseImageConstantAssociatedMap f S V).app M)).hom.app
          (op Q₀) ≫
        inverseImageAssociatedSectionEvaluation g ((etaleTorsorPullbackFunctor f G).obj V) M a' =
      inverseImageTwoStepSectionEvaluation f V M g a := by
  subst a'
  exact inverseImageAssociatedSectionEvaluation_comp_pullback f g V M a

set_option maxHeartbeats 3200000 in
/-- After the scalar extension unit, the single-place quotient evaluates in the projected frame
by the adjoint of the full-stage coefficient projection. -/
theorem cmIntegralTraitTameLambdaGenericProjection_sectionEvaluation [Etale d]
    {π : Oλ} (hπ : Irreducible π) :
    let rational : EtaleDerivedSections.ModuleSheaf (Y).left R := rationalSheaf
    let localGeneric : EtaleDerivedSections.ModuleSheaf (Y).left Oλ :=
      (J[j]).obj ((etaleAssociatedFunctor X (lambdaCover k)).obj (lambdaAction k))
    let source : EtaleDerivedSections.ModuleSheaf Z R := (I[d]).obj rational
    let target : EtaleDerivedSections.ModuleSheaf Z Oλ := (J[d]).obj localGeneric
    let rationalModule : ModuleCat.{0} R := (rationalAction k).V
    let localModule : ModuleCat.{0} Oλ := (lambdaAction k).V
    let rationalEvaluation : source.obj.obj (op Q) ⟶ ((Const).obj rationalModule).obj.obj (op Q) :=
      inverseImageAssociatedSectionEvaluation d (rationalCover k) (rationalAction k) b
    let localEvaluation : target.obj.obj (op Q) ⟶
        ((constantSheaf Z.smallEtaleTopology (ModuleCat.{0} Oλ)).obj localModule).obj.obj (op Q) :=
      λeval
    let sectionProjection : (E[Z]).obj source ⟶ target :=
      inverseImageScalarProjection (F := rational) (B := localGeneric) ev d (projection hπ i)
    let adjointMap : rationalModule ⟶ (res).obj localModule := adjoint hπ
    ((η).app source).hom.app (op Q) ≫ (res).map (sectionProjection.hom.app (op Q)) ≫
        (res).map localEvaluation ≫ ((γ).hom.app localModule).hom.app (op Q) =
      rationalEvaluation ≫ ((Const).map adjointMap).hom.app (op Q) := by
  dsimp only
  let e := (I[d]).map (genericAt k).hom
  let p := qFull hπ k
  let p₂ := inverseImageScalarProjectionTwoStep ev j d p
  have hp : E[Z].map e ≫ P[d] (projection hπ i) = p₂ := by
    rw [← inverseImageScalarProjection_precomp ev d (projection hπ i) (genericAt k).hom]
    exact congrArg (fun t => P[d] t)
      (cmIntegralTraitTameLambdaGenericProjection_precomp Kp hRep hEtale v dualityNaturality
        existence geometry hGen q hRigid U ρ ℓ lam hProper hdiv hℓ hπ i)
  have hpApp := congrArg (fun t => t.hom.app (op Q)) hp
  change (E[Z].map e).hom.app (op Q) ≫ (P[d] (projection hπ i)).hom.app (op Q) =
    p₂.hom.app (op Q) at hpApp
  have hη := congrArg (fun t => t.hom.app (op Q)) ((η).naturality e)
  change e.hom.app (op Q) ≫ ((η).app ((I[d]).obj rationalSheaf)).hom.app (op Q) =
    ((η).app _).hom.app (op Q) ≫ (res).map ((E[Z].map e).hom.app (op Q)) at hη
  let l : Q ⟶ (etaleObjectPullback (d ≫ j)).obj (lambdaCover k).V :=
    blift k b ≫ (etaleObjectPullback (d ≫ j)).map (λmap k).hom
  have hLocal : λeval = inverseImageTwoStepSectionEvaluation j (lambdaCover k) (lambdaAction k) d l :=
    scalarFrame_evaluation_of_lift_eq j d (lambdaCover k) (lambdaAction k) l (λlift k b)
      (scalarFrame_lift_comp Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid
        U ρ ℓ lam d k b)
  have hFull := cmIntegralTraitTameCoefficientGenericIso_sectionEvaluation Kp hRep hEtale v
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ d k b
  have hQuotient := cmIntegralTraitTameLambdaStageSheafIso_projection Kp hRep hEtale v.1
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hπ k
  have hStep := inverseImageScalarProjectionTwoStep_sectionEvaluation
    j (fullCover k) (fullAction k) d ev
    (λgroup k) (λmap k) (lambdaAction k) (quotient hπ) p hQuotient (blift k b)
  apply (cancel_epi (e.hom.app (op Q))).1
  rw [reassoc_of% hη, ← (res).map_comp_assoc, hpApp, hLocal]
  erw [reassoc_of% hFull]
  exact hStep

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
