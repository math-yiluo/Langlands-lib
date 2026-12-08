import Langlands.Shimura.PEL.HarrisKottwitzIntegralTraitTameTorsor
import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaLevel

/-! # Integral torsor diagram for a single coefficient place -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.Shimura.CompactOpenLevel
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.Coefficients Langlands.GaloisRepresentation
open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits

set_option autoImplicit false
open Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Global.AdelicFunctoriality
open Opposite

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
local notation "M" => cmHarrisTameLambdaLatticeAction Kp U ρ ℓ lam
local notation "𝔪" => IsLocalRing.maximalIdeal Oλ
local notation "groups" => torsionCongruenceGroups 𝔪 M
local notation "levels" => cmHarrisTameLambdaLevels Kp U ρ ℓ lam
local notation "level" r:arg => cmHarrisTameLambdaLevel Kp U ρ ℓ lam (Opposite.unop r)
local notation "models" => cmIntegralTraitTower hRep v
local notation "X" => ((models).obj U).left
local notation "levelLe" r:arg => cmHarrisTameLambdaLevel_le Kp U ρ ℓ lam (Opposite.unop r)
local notation "deckArrow" r:arg g:arg =>
  ObjectProperty.homMk (normalInverseArrow U.obj (level r).obj (levelLe r) g)
local notation "forgetArrow" r:arg => cmSmallTameInclusion (levelLe r)
local notation "tameTorsor" r:arg => cmIntegralTraitTameTorsor Kp hRep hEtale v dualityNaturality
  existence geometry hGen q hRigid (levelLe r)

private def geometricQuotientEquiv (r : ℕᵒᵖ) : (groups).obj r ≃*
    U.obj.subgroup ⧸ ((level r).obj.subgroup.subgroupOf U.obj.subgroup) :=
  QuotientGroup.quotientMulEquivOfEq (cmHarrisTameLambdaLevel_subgroupOf Kp U ρ ℓ lam r.unop).symm

private def lambdaTorsor (r : ℕᵒᵖ) : Action (X).Etale ((groups).obj r) :=
  (Action.res (X).Etale (geometricQuotientEquiv Kp U ρ ℓ lam r).toMonoidHom).obj (tameTorsor r)

local notation "torsor" r:arg => lambdaTorsor Kp hRep hEtale v dualityNaturality existence geometry
  hGen q hRigid U ρ ℓ lam r

private theorem lambdaTorsor_ρ_mk (r : ℕᵒᵖ) (g : U.obj.subgroup) :
    ((torsor r).ρ (QuotientGroup.mk g)).asHom.left = ((models).map (deckArrow r g)).left :=
  cmIntegralTraitTameTorsor_ρ_mk Kp hRep hEtale v dualityNaturality existence geometry hGen q
    hRigid (levelLe r) g

omit [IsCMField F] in
private theorem forgetArrow_naturality {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (levels).map f ≫ forgetArrow j = forgetArrow i := by
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  exact mul_one 1

private def lambdaTorsorTransition {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (torsor i).V ⟶ (torsor j).V :=
  MorphismProperty.Over.homMk ((models).map ((levels).map f)).left (by
    change ((models).map ((levels).map f)).left ≫ ((models).map (forgetArrow j)).left =
      ((models).map (forgetArrow i)).left
    rw [← Over.comp_left, ← Functor.map_comp, forgetArrow_naturality])

local notation "transition" f:arg => lambdaTorsorTransition Kp hRep hEtale v dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam f

private def lambdaTorsorTower : ℕᵒᵖ ⥤ (X).Etale where
  obj r := (torsor r).V
  map f := transition f
  map_id r := by
    apply MorphismProperty.Over.Hom.ext
    change ((models).map ((levels).map (𝟙 r))).left = 𝟙 _
    rw [(levels).map_id, (models).map_id]
    rfl
  map_comp f a := by
    apply MorphismProperty.Over.Hom.ext
    change ((models).map ((levels).map (f ≫ a))).left =
      ((models).map ((levels).map f)).left ≫ ((models).map ((levels).map a)).left
    rw [(levels).map_comp, (models).map_comp, Over.comp_left]

omit [IsCMField F] in
private theorem levelMap_deck_comm {i j : ℕᵒᵖ} (f : i ⟶ j) (g : U.obj.subgroup) :
    deckArrow i g ≫ (levels).map f = (levels).map f ≫ deckArrow j g := by
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  change g.1⁻¹ * (1 : TameGroup D p) = 1 * g.1⁻¹
  exact (mul_one g.1⁻¹).trans (one_mul g.1⁻¹).symm

private theorem lambdaTorsorTransition_comm {i j : ℕᵒᵖ} (f : i ⟶ j) (γ : (groups).obj i) :
    ((torsor i).ρ γ).asHom ≫ transition f =
      transition f ≫ ((torsor j).ρ (((groups).map f).hom γ)).asHom := by
  induction γ using QuotientGroup.induction_on with
  | H g =>
    apply MorphismProperty.Over.Hom.ext
    change ((torsor i).ρ (QuotientGroup.mk g)).asHom.left ≫ ((models).map ((levels).map f)).left =
      ((models).map ((levels).map f)).left ≫ ((torsor j).ρ (QuotientGroup.mk g)).asHom.left
    rw [lambdaTorsor_ρ_mk, lambdaTorsor_ρ_mk, ← Over.comp_left, ← Over.comp_left,
      ← (models).map_comp, ← (models).map_comp, levelMap_deck_comm]

/-- The integral covers at the exact single-place coefficient levels, with
forgetting maps equivariant for the congruence quotient projections. -/
def cmIntegralTraitLambdaCovers : EquivariantDiagram groups (X).Etale where
  obj := lambdaTorsorTower Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam
  ρ r := (torsor r).ρ
  comm := lambdaTorsorTransition_comm Kp hRep hEtale v dualityNaturality existence geometry
    hGen q hRigid U ρ ℓ lam

local notation "covers" => cmIntegralTraitLambdaCovers Kp hRep hEtale v dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam

/-- The structure map of a coefficient cover is the represented forgetting map. -/
theorem cmIntegralTraitLambdaCovers_hom (r : ℕᵒᵖ) :
    ((covers).obj.obj r).hom = ((models).map (forgetArrow r)).left := rfl

/-- The underlying transition is forgetting tame level on the integral models. -/
theorem cmIntegralTraitLambdaCovers_map_left {i j : ℕᵒᵖ} (f : i ⟶ j) :
    ((covers).obj.map f).left = ((models).map ((levels).map f)).left := rfl

/-- The underlying deck map is inverse translation on the represented tame level. -/
theorem cmIntegralTraitLambdaCovers_ρ_mk (r : ℕᵒᵖ) (g : U.obj.subgroup) :
    ((covers).ρ r (QuotientGroup.mk g)).asHom.left = ((models).map (deckArrow r g)).left :=
  lambdaTorsor_ρ_mk Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam r g

/-- Each action in the single-place diagram makes its cover a finite geometric torsor. -/
theorem cmIntegralTraitLambdaCovers_isFiniteGeometricTorsor (r : ℕᵒᵖ) :
    IsFiniteGeometricTorsor X ((covers).action r) := by
  obtain ⟨hFin, hMap, hSurj, hFree⟩ :=
    cmIntegralTraitTameTorsor_isFiniteGeometricTorsor Kp hRep hEtale v dualityNaturality
      existence geometry hGen q hRigid (levelLe r)
  let e := geometricQuotientEquiv Kp U ρ ℓ lam r
  refine ⟨Finite.of_injective e e.injective, hMap, hSurj, ?_⟩
  intro Ω _ _ a b hab
  obtain ⟨g, hg, hUnique⟩ := hFree Ω a b hab
  refine ⟨e.symm g, ?_, fun k hk =>
    e.injective ((hUnique (e k) hk).trans (e.apply_symm_apply g).symm)⟩
  change a ≫ ((tameTorsor r).ρ (e (e.symm g))).asHom.left = b
  exact (congrArg (fun x => a ≫ ((tameTorsor r).ρ x).asHom.left) (e.apply_symm_apply g)).trans hg

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
