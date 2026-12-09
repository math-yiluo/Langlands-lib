import Langlands.Shimura.Coefficients.EtaleCoverComparisonProof
import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaStageAction

/-! # The single-place comparison of Harris coefficient covers -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open ModuleCat NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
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
variable (v : Global.FinitePlace F) [v.asIdeal.LiesOver (rationalPrimePlace p).asIdeal]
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

private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "Oλ" => CoefficientIntegers lam.1
local notation "𝔪" => IsLocalRing.maximalIdeal Oλ
local notation "ev" =>
  Pi.evalRingHom (fun l : FinitePlacesAbove K ℓ.1 => CoefficientIntegers l.1) lam
local notation "m" => harrisCoefficientPrime ℓ.1
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ.1
local notation "models" => cmIntegralTraitTower hRep v
local notation "X" => ((models).obj U).left
local notation "V" k:arg => cmHarrisTameCoefficientLevel Kp ρ ℓ U m hm k
local notation "Vλ" k:arg => cmHarrisTameLambdaLevel Kp U ρ ℓ lam k
local notation "fullLe" k:arg => cmHarrisTameCoefficientLevel_le Kp ρ ℓ U m hm k
local notation "lambdaLe" k:arg => cmHarrisTameLambdaLevel_le Kp U ρ ℓ lam k
local notation "refines" k:arg => cmHarrisTameCoefficientLevel_le_lambda Kp U ρ ℓ lam k
local notation "refinement" k:arg => cmSmallTameInclusion (refines k)
local notation "quotientMap" => cmHarrisTameLambdaResidualMap Kp U ρ ℓ lam
local notation "G" k:arg => U.obj.subgroup ⧸ ((V k).obj.subgroup.subgroupOf U.obj.subgroup)
local notation "Mλ" => cmHarrisTameLambdaLatticeAction Kp U ρ ℓ lam
local notation "lambdaCovers" => cmIntegralTraitLambdaCovers Kp hRep hEtale v dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam
local notation "lambdaTorsor" k:arg => (lambdaCovers).action (op k)
local notation "lambdaModule" k:arg => (congruenceCoefficientDiagram 𝔪 Mλ).action (op k)
local notation "fullAction" => cmHarrisTameFullStageAction Kp U ρ ℓ

private local instance (k : ℕ) : ((V k).obj.subgroup.subgroupOf U.obj.subgroup).Normal :=
  cmHarrisTameCoefficientLevel_normal Kp ρ ℓ U m hm k

/-- The full coefficient cover on the trait model, with the tame quotient action. -/
abbrev cmIntegralTraitFullCoefficientTorsor (k : ℕ) : Action (X).Etale (G k) :=
  cmIntegralTraitTameTorsor Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid (fullLe k)

local notation "fullTorsor" => cmIntegralTraitFullCoefficientTorsor Kp hRep hEtale v dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ

/-- The full coefficient cover is a finite geometric torsor. -/
theorem cmIntegralTraitFullCoefficientTorsor_isFiniteGeometricTorsor (k : ℕ) :
    IsFiniteGeometricTorsor X (fullTorsor k) :=
  cmIntegralTraitTameTorsor_isFiniteGeometricTorsor Kp hRep hEtale v dualityNaturality
    existence geometry hGen q hRigid (fullLe k)

local notation "fullDeck" k:arg g:arg =>
  ObjectProperty.homMk (normalInverseArrow U.obj (V k).obj (fullLe k) g)
local notation "lambdaDeck" k:arg g:arg =>
  ObjectProperty.homMk (normalInverseArrow U.obj (Vλ k).obj (lambdaLe k) g)

private theorem refinement_comp_forget (k : ℕ) :
    refinement k ≫ cmSmallTameInclusion (lambdaLe k) = cmSmallTameInclusion (fullLe k) := by
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  exact mul_one 1

private theorem refinement_comm_deck (k : ℕ) (g : U.obj.subgroup) :
    fullDeck k g ≫ refinement k = refinement k ≫ lambdaDeck k g := by
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  change g.1⁻¹ * (1 : TameGroup D p) = 1 * g.1⁻¹
  exact (mul_one g.1⁻¹).trans (one_mul g.1⁻¹).symm

/-- Forgetting full coefficient level down to the single-place coefficient level
is equivariant for the projection on the tame residual groups. -/
def cmIntegralTraitTameLambdaStageCoverMap (k : ℕ) :
    fullTorsor k ⟶ (Action.res (X).Etale (quotientMap k)).obj (lambdaTorsor k) where
  hom := MorphismProperty.Over.homMk ((models).map (refinement k)).left (by
    change ((models).map (refinement k)).left ≫
        ((models).map (cmSmallTameInclusion (lambdaLe k))).left =
      ((models).map (cmSmallTameInclusion (fullLe k))).left
    rw [← Over.comp_left, ← Functor.map_comp, refinement_comp_forget])
  comm := by
    intro γ
    induction γ using QuotientGroup.induction_on with
    | H g =>
      apply MorphismProperty.Over.Hom.ext
      change ((fullTorsor k).ρ (QuotientGroup.mk g)).asHom.left ≫
          ((models).map (refinement k)).left =
        ((models).map (refinement k)).left ≫ ((lambdaCovers).ρ (op k) (QuotientGroup.mk g)).asHom.left
      rw [cmIntegralTraitTameTorsor_ρ_mk, cmIntegralTraitLambdaCovers_ρ_mk Kp hRep hEtale v
          dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam (op k) g,
        ← Over.comp_left, ← Over.comp_left, ← Functor.map_comp, ← Functor.map_comp,
        refinement_comm_deck]

local notation "coverMap" => cmIntegralTraitTameLambdaStageCoverMap Kp hRep hEtale v dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam
local notation "lambdaAction" => cmHarrisTameLambdaStageAction Kp U ρ ℓ lam
local notation "assocFull" k:arg => etaleAssociatedFunctor X (fullTorsor k)
local notation "assocLambda" k:arg => etaleAssociatedFunctor X (lambdaTorsor k)

/-- Pulling the local coefficient representation to the finer cover gives the
same associated sheaf over the integral model. -/
def cmIntegralTraitTameLambdaStageCrossCoverIso (k : ℕ) :
    (assocLambda k).obj (lambdaModule k) ≅ (assocFull k).obj (lambdaAction k) := by
  let hLocal := cmIntegralTraitLambdaCovers_isFiniteGeometricTorsor Kp hRep hEtale v
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam (op k)
  let hFull := cmIntegralTraitFullCoefficientTorsor_isFiniteGeometricTorsor Kp hRep hEtale v
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ k
  letI := etaleAssociatedCoverComparison X _ _ (lambdaTorsor k) (fullTorsor k)
    hLocal hFull (quotientMap k) (coverMap k) Oλ (lambdaModule k)
  exact asIso (etaleCrossCoverMap X (quotientMap k) (coverMap k)
    (𝟙 ((Action.res (ModuleCat.{0} Oλ) (quotientMap k)).obj (lambdaModule k))))

local notation "crossCoverIso" => cmIntegralTraitTameLambdaStageCrossCoverIso Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam

/-- The cokernel of the scalar-extended full coefficient sheaf on the integral
model is the sheaf associated with the actual single-place cover. -/
def cmIntegralTraitTameLambdaStageSheafIso {π : Oλ} (hπ : Irreducible π) (k : ℕ) :
    cokernel (π ^ k • 𝟙 ((sheafExtendScalars ev X).obj ((assocFull k).obj (fullAction k)))) ≅
      (assocLambda k).obj (lambdaModule k) :=
  cmHarrisTameLambdaStageAssociatedIso Kp U ρ ℓ lam hπ k (fullTorsor k)
    (cmIntegralTraitFullCoefficientTorsor_isFiniteGeometricTorsor Kp hRep hEtale v
      dualityNaturality existence geometry hGen q hRigid U ρ ℓ k) ≪≫ (crossCoverIso k).symm

/-- On the full cover, composing the sheaf comparison with the scalar quotient
projection induces the equivariant lattice projection. -/
@[reassoc] theorem cmIntegralTraitTameLambdaStageSheafIso_projection {π : Oλ}
    (hπ : Irreducible π) (k : ℕ) :
    cokernel.π _ ≫ (cmIntegralTraitTameLambdaStageSheafIso Kp hRep hEtale v
      dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam hπ k).hom ≫ (crossCoverIso k).hom =
      (constantAssociatedExtendScalarsComparison ev X (fullTorsor k)).app (fullAction k) ≫
        (assocFull k).map (cmHarrisTameLambdaStageQuotient Kp U ρ ℓ lam hπ k) := by
  let hFull := cmIntegralTraitFullCoefficientTorsor_isFiniteGeometricTorsor Kp hRep hEtale v
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ k
  let e := cmHarrisTameLambdaStageAssociatedIso Kp U ρ ℓ lam hπ k (fullTorsor k) hFull
  let c := crossCoverIso k
  change cokernel.π _ ≫ (e.hom ≫ c.inv) ≫ c.hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact cmHarrisTameLambdaStageAssociatedIso_projection Kp U ρ ℓ lam hπ k (fullTorsor k) hFull

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
