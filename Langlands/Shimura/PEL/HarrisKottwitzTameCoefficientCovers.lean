import Langlands.Shimura.Coefficients.VaryingSystemGroupCoverChange
import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaStageCovers

/-! # The inverse tower of full tame Harris coefficient covers -/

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

local notation "wide" V:arg => Kp.smallProductLevelFunctor.obj V
local notation "m" => harrisCoefficientPrime ℓ.1
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ.1
local notation "V" i:arg => cmHarrisTameCoefficientLevel Kp ρ ℓ U m hm (Opposite.unop i)
local notation "fullLe" i:arg => cmHarrisTameCoefficientLevel_le Kp ρ ℓ U m hm (Opposite.unop i)
local notation "fullKernel" i:arg => (V i).obj.subgroup.subgroupOf U.obj.subgroup
local notation "models" => cmIntegralTraitTower hRep v
local notation "X" => ((models).obj U).left
local notation "fullTorsor" i:arg => cmIntegralTraitFullCoefficientTorsor Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ (Opposite.unop i)

private local instance (i : ℕᵒᵖ) : (fullKernel i).Normal :=
  cmHarrisTameCoefficientLevel_normal Kp ρ ℓ U m hm i.unop

private theorem levelAntitone {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (V i).obj.subgroup ≤ (V j).obj.subgroup :=
  Subgroup.map_mono (cmHarrisCoefficientLevel_antitone D ρ ℓ.1 (wide U) m hm (leOfHom f.unop))

local notation "forget" f:arg => cmSmallTameInclusion (levelAntitone Kp U ρ ℓ f)
local notation "toBase" i:arg => cmSmallTameInclusion (fullLe i)
local notation "deck" i:arg g:arg =>
  ObjectProperty.homMk (normalInverseArrow U.obj (V i).obj (fullLe i) g)
local notation "fullGroup" i:arg => (U.obj.subgroup ⧸ fullKernel i)

private def fullGroupMap {i j : ℕᵒᵖ} (f : i ⟶ j) : fullGroup i →* fullGroup j :=
  QuotientGroup.map _ _ (MonoidHom.id _)
    (Subgroup.comap_mono (levelAntitone Kp U ρ ℓ f))

private theorem fullGroupMap_id (i : ℕᵒᵖ) :
    fullGroupMap Kp U ρ ℓ (𝟙 i) = MonoidHom.id (fullGroup i) :=
  QuotientGroup.map_id _ _

private theorem fullGroupMap_comp {i j k : ℕᵒᵖ} (f : i ⟶ j) (a : j ⟶ k) :
    (fullGroupMap Kp U ρ ℓ a).comp (fullGroupMap Kp U ρ ℓ f) =
      fullGroupMap Kp U ρ ℓ (f ≫ a) := by
  simpa only [fullGroupMap, MonoidHom.id_comp] using
    (QuotientGroup.map_comp_map (fullKernel i) (fullKernel j) (fullKernel k)
      (MonoidHom.id U.obj.subgroup) (MonoidHom.id U.obj.subgroup)
      (Subgroup.comap_mono (levelAntitone Kp U ρ ℓ f))
      (Subgroup.comap_mono (levelAntitone Kp U ρ ℓ a)))

/-- The tame residual groups of the full coefficient levels form an inverse tower
whose transition maps retain the representatives in the base level. -/
def cmHarrisTameFullCoefficientGroups : ℕᵒᵖ ⥤ GrpCat where
  obj i := GrpCat.of (fullGroup i)
  map f := GrpCat.ofHom (fullGroupMap Kp U ρ ℓ f)
  map_id i := by
    apply GrpCat.hom_ext
    exact fullGroupMap_id Kp U ρ ℓ i
  map_comp f a := by
    apply GrpCat.hom_ext
    exact (fullGroupMap_comp Kp U ρ ℓ f a).symm

local notation "groups" => cmHarrisTameFullCoefficientGroups Kp U ρ ℓ
local notation "rationalGroups" => cmHarrisCoefficientGroups D ρ ℓ.1 (wide U) m hm
local notation "lambdaGroups" => torsionCongruenceGroups
  (IsLocalRing.maximalIdeal (CoefficientIntegers lam.1)) (cmHarrisTameLambdaLatticeAction Kp U ρ ℓ lam)

/-- Insertion at the hyperspecial factor gives the comparison of the tame and
full rational residual groups at every exponent. -/
def cmHarrisTameFullCoefficientGroupComparison : groups ⟶ rationalGroups where
  app i := GrpCat.ofHom (cmHarrisTameFullResidualEquiv Kp U ρ ℓ i.unop).toMonoidHom
  naturality {i j} f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro γ
    induction γ using QuotientGroup.induction_on
    rfl

/-- The projections from the full tame quotients to the single-place quotients
commute with coefficient-level reduction. -/
def cmHarrisTameLambdaResidualProjection : groups ⟶ lambdaGroups where
  app i := GrpCat.ofHom (cmHarrisTameLambdaResidualMap Kp U ρ ℓ lam i.unop)
  naturality {i j} f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro γ
    induction γ using QuotientGroup.induction_on
    rfl

private theorem forget_comp_toBase {i j : ℕᵒᵖ} (f : i ⟶ j) :
    forget f ≫ toBase j = toBase i := by
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  exact mul_one 1

private theorem forget_comm_deck {i j : ℕᵒᵖ} (f : i ⟶ j) (g : U.obj.subgroup) :
    deck i g ≫ forget f = forget f ≫ deck j g := by
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  change g.1⁻¹ * (1 : TameGroup D p) = 1 * g.1⁻¹
  exact (mul_one g.1⁻¹).trans (one_mul g.1⁻¹).symm

private def fullTransition {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (fullTorsor i).V ⟶ (fullTorsor j).V :=
  MorphismProperty.Over.homMk ((models).map (forget f)).left (by
    change ((models).map (forget f)).left ≫ ((models).map (toBase j)).left =
      ((models).map (toBase i)).left
    rw [← Over.comp_left, ← (models).map_comp, forget_comp_toBase Kp U ρ ℓ f])

local notation "transition" f:arg => fullTransition Kp hRep hEtale v dualityNaturality existence
  geometry hGen q hRigid U ρ ℓ f

private theorem fullTransition_comm {i j : ℕᵒᵖ} (f : i ⟶ j) (γ : (groups).obj i) :
    ((fullTorsor i).ρ γ).asHom ≫ transition f =
      transition f ≫ ((fullTorsor j).ρ (((groups).map f).hom γ)).asHom := by
  induction γ using QuotientGroup.induction_on with
  | H g =>
    apply MorphismProperty.Over.Hom.ext
    change ((fullTorsor i).ρ (QuotientGroup.mk g)).asHom.left ≫
        ((models).map (forget f)).left =
      ((models).map (forget f)).left ≫ ((fullTorsor j).ρ (QuotientGroup.mk g)).asHom.left
    rw [cmIntegralTraitTameTorsor_ρ_mk, cmIntegralTraitTameTorsor_ρ_mk,
      ← Over.comp_left, ← Over.comp_left, ← (models).map_comp, ← (models).map_comp,
      forget_comm_deck Kp U ρ ℓ f g]

/-- The actual full coefficient covers on the integral model, with the
equivariant forgetful maps between them. -/
def cmIntegralTraitFullCoefficientCovers : EquivariantDiagram groups (X).Etale where
  obj :=
    { obj := fun i => (fullTorsor i).V
      map := fun f => transition f
      map_id := by
        intro i
        apply MorphismProperty.Over.Hom.ext
        have h : forget (𝟙 i) = 𝟙 (V i) := by
          apply ObjectProperty.hom_ext
          apply CompactOpenLevel.Arrow.ext
          rfl
        change ((models).map (forget (𝟙 i))).left = 𝟙 _
        rw [h, (models).map_id]
        rfl
      map_comp := by
        intro i j k f a
        apply MorphismProperty.Over.Hom.ext
        have h : forget (f ≫ a) = forget f ≫ forget a := by
          apply ObjectProperty.hom_ext
          apply CompactOpenLevel.Arrow.ext
          exact (mul_one 1).symm
        change ((models).map (forget (f ≫ a))).left =
          ((models).map (forget f)).left ≫ ((models).map (forget a)).left
        rw [h, (models).map_comp, Over.comp_left] }
  ρ i := (fullTorsor i).ρ
  comm := fullTransition_comm Kp hRep hEtale v dualityNaturality existence geometry
    hGen q hRigid U ρ ℓ

local notation "fullCovers" => cmIntegralTraitFullCoefficientCovers Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ
local notation "lambdaCovers" => cmIntegralTraitLambdaCovers Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam
local notation "projection" => cmHarrisTameLambdaResidualProjection Kp U ρ ℓ lam
local notation "stageCoverMap" i:arg => cmIntegralTraitTameLambdaStageCoverMap Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam (Opposite.unop i)
local notation "refinement" i:arg => cmSmallTameInclusion
  (cmHarrisTameCoefficientLevel_le_lambda Kp U ρ ℓ lam (Opposite.unop i))
local notation "lambdaLevels" => cmHarrisTameLambdaLevels Kp U ρ ℓ lam

/-- The equivariant maps from the full covers to the single-place covers form
a morphism over the projection of the two residual group towers. -/
def cmIntegralTraitFullCoefficientCoverProjection :
    fullCovers ⟶ (EquivariantDiagram.groupRestriction (X).Etale projection).obj lambdaCovers where
  hom :=
    { app := fun i => (stageCoverMap i).hom
      naturality := by
        intro i j f
        apply MorphismProperty.Over.Hom.ext
        have h : forget f ≫ refinement j = refinement i ≫ (lambdaLevels).map f := by
          apply ObjectProperty.hom_ext
          apply CompactOpenLevel.Arrow.ext
          rfl
        change ((models).map (forget f)).left ≫ ((models).map (refinement j)).left =
          ((models).map (refinement i)).left ≫ ((lambdaCovers).obj.map f).left
        rw [cmIntegralTraitLambdaCovers_map_left, ← Over.comp_left, ← Over.comp_left,
          ← (models).map_comp, ← (models).map_comp, h] }
  comm i g := (stageCoverMap i).comm g

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
