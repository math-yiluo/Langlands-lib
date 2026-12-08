import Langlands.Shimura.PEL.HarrisKottwitzIntegralTraitTower
import Langlands.Shimura.PEL.HarrisKottwitzTameDeck
import Langlands.Shimura.PEL.HarrisTaylorCMLevelTransportLaws
import Langlands.AlgebraicGeometry.FiniteEtale.TraitModelDeckAction

/-! # Normal tame covers of the integral Harris models -/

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

open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.Coefficients

variable (hRep : IntegralRepresentabilityStatement Dat P hAway compatibility)
variable (hEtale : IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility)
variable (v : Global.FinitePlace F) [v.asIdeal.LiesOver (rationalPrimePlace p).asIdeal]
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
local notation "wide" U:arg => Kp.smallProductLevelFunctor.obj U
set_option hygiene false in
local notation "models" => cmIntegralTraitTower hRep v
set_option hygiene false in
local notation "genericInclusion" U:arg => cmIntegralTraitGenericInclusion hRep v Kp dualityNaturality
  existence geometry hGen q U
local notation "schemes" => cmSchemeTower D C P.preservation P.composition P.unitCoherence P.associativity
  P.comparison P.symmetry P.stability P.square P.universality dualityNaturality
  P.polarizationBaseChange compatibility h torsionFiniteEtale q
local notation "rationalModels" => Kp.smallProductLevelFunctor ⋙ representedCMOverTower D C
  P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  P.square P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  (chosenCMLevelRepresentation D C P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability P.square P.universality dualityNaturality
    P.polarizationBaseChange compatibility h torsionFiniteEtale q)

variable {U V : SmallTameLevel D p} (hVU : V.obj.subgroup ≤ U.obj.subgroup)
variable [hNormal : ((wide V).obj.subgroup.subgroupOf (wide U).obj.subgroup).Normal]

set_option hygiene false in
local notation "G" => SmallCMResidualGroup D (wide U) (wide V)
local notation "incl" => cmSmallTameInclusion hVU
local notation "Ψ" => ((models).map incl).left
local notation "gVleU" => smallProductLevel_le Kp hVU
local notation "genericTorsor" => cmNormalGeometricTorsor_of_dominantCriterion D C
  P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  P.square P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  (wide U) (wide V) gVleU q existence geometry (hRigid (wide U))
  Langlands.AlgebraicGeometry.DominantUnramifiedEtaleProof.dominantUnramifiedEtale.{0}

/-- The finite étale cover given by normal tame inclusion on the actual trait models. -/
def cmIntegralTraitNormalCover : Cover ((models).obj U).left :=
  ⟨Over.mk Ψ, cmIntegralTraitTower_finiteEtale hRep v hEtale incl⟩

/-- The lift of each generic deck transformation by the tame arrow at a quotient representative. -/
def cmIntegralTraitNormalDeck (γ : G) : ((models).obj V).left ⟶ ((models).obj V).left :=
  ((models).map (cmSmallTameNormalInverseArrow Kp hVU γ.out)).left

local notation "deck" => cmIntegralTraitNormalDeck hRep v Kp hVU

omit [IsCMField F] in
/-- The deck lift lies over the trait, since it is a morphism in the trait tower. -/
theorem cmIntegralTraitNormalDeck_over (γ : G) :
    deck γ ≫ ((models).obj V).hom = ((models).obj V).hom :=
  Over.w _

/-- The generic fibre of the normal cover is the forgetful map of rational product levels. -/
theorem cmIntegralTraitNormalCover_generic :
    IsPullback (genericInclusion V) (genericTorsor).val.V.hom Ψ (genericInclusion U) := by
  have gn := cmIntegralTraitGenericInclusion_naturality hRep v Kp dualityNaturality
    existence geometry hGen q incl
  rw [Functor.comp_map, cmSmallTameInclusion_product Kp hVU] at gn
  refine IsPullback.of_bot ?_ gn
    (cmIntegralTraitGenericInclusion_isPullback hRep v Kp dualityNaturality existence geometry hGen q U)
  have hl : (genericTorsor).val.V.hom = ((rationalModels).map incl).left := by
    rw [Functor.comp_map, cmSmallTameInclusion_product Kp hVU]
    rfl
  rw [hl, Over.w ((rationalModels).map incl), Over.w ((models).map incl)]
  exact cmIntegralTraitGenericInclusion_isPullback hRep v Kp dualityNaturality existence geometry hGen q V

/-- The chosen tame lift induces the given generic deck transformation. -/
theorem cmIntegralTraitNormalDeck_generic (γ : G) :
    (genericInclusion V) ≫ deck γ = ((genericTorsor).val.ρ γ).asHom.left ≫ (genericInclusion V) := by
  rw [cmIntegralTraitNormalDeck, cmIntegralTraitGenericInclusion_naturality,
    Functor.comp_map]
  change (schemes).map (Kp.smallProductLevelFunctor.map
    (cmSmallTameNormalInverseArrow Kp hVU γ.out)) ≫ _ = _
  rw [cmSmallTameNormalInverseArrow_map_eq Kp hVU (schemes)
    (fun f hf => cmSchemeTower_map_eq_id_of_mem D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality dualityNaturality
      P.polarizationBaseChange compatibility h torsionFiniteEtale q f hf)]
  congr 1
  have hmk : QuotientGroup.mk γ.out = γ := Quotient.out_eq γ
  conv_rhs => rw [← hmk]
  rfl

include dualityNaturality existence geometry hGen q hRigid in
/-- Each lift preserves the cover map, by uniqueness of extension from the dense generic fibre. -/
theorem cmIntegralTraitNormalDeck_over_cover (γ : G) : deck γ ≫ Ψ = Ψ := by
  have := cmIntegralTraitTower_smooth hRep v V
  have : IsSeparated ((models).obj U).hom :=
    MorphismProperty.pullback_snd (P := @IsSeparated) _ _
      ((hRep U.obj U.property).2 (cmIntegralRepresentation hRep U)).2.1
  have : IsReduced ((models).obj V).left :=
    SmoothReducedBase.isReduced_of_smooth_over_spec _ _ ((models).obj V).hom
  have : IsDominant (genericInclusion V) :=
    ⟨TraitModel.dense_range_of_isPullback
      (cmIntegralTraitGenericInclusion_isPullback hRep v Kp dualityNaturality existence geometry hGen q V)⟩
  refine ext_of_isDominant_of_isSeparated ((models).obj U).hom ?_ (genericInclusion V) ?_
  · rw [Category.assoc, Over.w ((models).map incl), cmIntegralTraitNormalDeck_over]
  · have hg := (cmIntegralTraitNormalCover_generic hRep v Kp dualityNaturality existence geometry
      hGen q hRigid hVU).w
    rw [← Category.assoc, cmIntegralTraitNormalDeck_generic hRep v Kp dualityNaturality
      existence geometry hGen q hRigid hVU, Category.assoc, hg, ← Category.assoc,
      MorphismProperty.Over.w ((genericTorsor).val.ρ γ).asHom]

/-- The actual normal tame cover is finite étale with an action extending the full deck action. -/
def cmIntegralTraitNormalAction : Action (Cover ((models).obj U).left) G := by
  haveI := cmIntegralTraitTower_smooth hRep v U
  exact modelDeckAction (genericTorsor).val (cmIntegralTraitNormalCover hRep hEtale v hVU) deck
    (cmIntegralTraitGenericInclusion_isPullback hRep v Kp dualityNaturality existence geometry hGen q U)
    (cmIntegralTraitNormalCover_generic hRep v Kp dualityNaturality existence geometry hGen q hRigid hVU)
    (cmIntegralTraitNormalDeck_over_cover hRep v Kp dualityNaturality existence geometry hGen q hRigid hVU)
    (cmIntegralTraitNormalDeck_generic hRep v Kp dualityNaturality existence geometry hGen q hRigid hVU)

local notation "modelAction" => cmIntegralTraitNormalAction hRep hEtale v Kp dualityNaturality
  existence geometry hGen q hRigid hVU

/-- The normal tame cover as an action in the small étale site of the base model. -/
abbrev cmIntegralTraitNormalTorsor : Action (((models).obj U).left).Etale G :=
  ((coverToEtale ((models).obj U).left).mapAction G).obj modelAction

/-- The deck action on the actual trait model is a finite geometric torsor. -/
theorem cmIntegralTraitNormalTorsor_isFiniteGeometricTorsor :
    IsFiniteGeometricTorsor ((models).obj U).left
      (cmIntegralTraitNormalTorsor hRep hEtale v Kp dualityNaturality existence geometry hGen q hRigid hVU) := by
  have := cmIntegralTraitTower_smooth hRep v U
  exact modelDeckAction_isFiniteGeometricTorsor (genericTorsor).val
    (cmIntegralTraitNormalCover hRep hEtale v hVU) deck
    (cmIntegralTraitGenericInclusion_isPullback hRep v Kp dualityNaturality existence geometry hGen q U)
    (cmIntegralTraitNormalCover_generic hRep v Kp dualityNaturality existence geometry hGen q hRigid hVU)
    (cmIntegralTraitNormalDeck_over_cover hRep v Kp dualityNaturality existence geometry hGen q hRigid hVU)
    (cmIntegralTraitNormalDeck_generic hRep v Kp dualityNaturality existence geometry hGen q hRigid hVU)
    (genericTorsor).property

/-- The generic inclusion compares the original torsor equivariantly with the
restriction of the normal tame cover on the trait. -/
def cmIntegralTraitNormalTorsor_genericComparison :
    (genericTorsor).val ⟶ (etaleTorsorPullbackFunctor (genericInclusion U) G).obj
      (cmIntegralTraitNormalTorsor hRep hEtale v Kp dualityNaturality existence geometry hGen q hRigid hVU) := by
  let j := genericInclusion U
  let T := cmIntegralTraitNormalTorsor hRep hEtale v Kp dualityNaturality existence geometry hGen q hRigid hVU
  let a := pullback.lift (genericInclusion V) (genericTorsor).val.V.hom
    (cmIntegralTraitNormalCover_generic hRep v Kp dualityNaturality existence geometry hGen q hRigid hVU).w
  refine ⟨MorphismProperty.Over.homMk a (pullback.lift_snd _ _ _), ?_⟩
  intro γ
  apply MorphismProperty.Over.Hom.ext
  change ((genericTorsor).val.ρ γ).asHom.left ≫ a =
    a ≫ (((etaleTorsorPullbackFunctor j G).obj T).ρ γ).asHom.left
  have ha₁ : a ≫ pullback.fst T.V.hom j = genericInclusion V := pullback.lift_fst _ _ _
  have ha₂ : a ≫ pullback.snd T.V.hom j = (genericTorsor).val.V.hom := pullback.lift_snd _ _ _
  have hf := etaleTorsorPullbackFunctor_ρ_fst j T γ
  have hs := etaleTorsorPullbackFunctor_ρ_snd j T γ
  apply pullback.hom_ext
  · change (_ ≫ a) ≫ pullback.fst T.V.hom j =
      (a ≫ (((etaleTorsorPullbackFunctor j G).obj T).ρ γ).asHom.left) ≫ pullback.fst T.V.hom j
    rw [Category.assoc, Category.assoc, ha₁, hf, ← Category.assoc, ha₁]
    exact (cmIntegralTraitNormalDeck_generic hRep v Kp dualityNaturality existence geometry
      hGen q hRigid hVU γ).symm
  · change (_ ≫ a) ≫ pullback.snd T.V.hom j =
      (a ≫ (((etaleTorsorPullbackFunctor j G).obj T).ρ γ).asHom.left) ≫ pullback.snd T.V.hom j
    rw [Category.assoc, Category.assoc, ha₂, hs, ha₂]
    exact MorphismProperty.Over.w ((genericTorsor).val.ρ γ).asHom

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
