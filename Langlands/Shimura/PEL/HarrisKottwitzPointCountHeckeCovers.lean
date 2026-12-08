import Langlands.Shimura.PEL.HarrisKottwitzPointCountHeckeFrames
import Langlands.Shimura.PEL.HarrisKottwitzPointCountNormalCover
import Langlands.Shimura.PEL.HarrisKottwitzPointCountLambdaCovers

/-! # The common tame Hecke cover and its two frame maps -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.Global.AdelicFunctoriality
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients Langlands.GaloisRepresentation
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite

set_option autoImplicit false
set_option Elab.async false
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
variable {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat)
variable {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}
variable {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
variable {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
variable (hRep : IntegralRepresentabilityStatement Dat P hAway compatibility)
variable (hEtale : IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility)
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
variable {Vcoeff : Type} [AddCommGroup Vcoeff] [Module K Vcoeff] [Module.Finite K Vcoeff]
variable (U : SmallTameLevel D p)
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation Vcoeff)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1) (g : TameGroup D p)
variable (v : FinitePlacesAbove F (rationalPrimePlace p))

private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2
local notation "W" => cmSmallTameHeckeLevel U g
local notation "Uλ" r:arg => cmHarrisTameLambdaLevel Kp U ρ ℓ lam (Opposite.unop r + 1)
local notation "Uλle" r:arg => cmHarrisTameLambdaLevel_le Kp U ρ ℓ lam (Opposite.unop r + 1)
local notation "N" r:arg => cmHarrisPointCountHeckeFrameLevel Kp U ρ ℓ lam g r
local notation "Nle" r:arg => cmHarrisPointCountHeckeFrameLevel_le Kp U ρ ℓ lam g r
local notation "models" => cmHarrisPointCountTraitTower hRep v
local notation "X" => ((models).obj U).left
local notation "Z" => ((models).obj W).left
local notation "𝔪" => IsLocalRing.maximalIdeal (CoefficientIntegers lam.1)
local notation "M" => cmHarrisTameLambdaLatticeAction Kp U ρ ℓ lam
local notation "groups" => cmGeometricExponentShift 1 ⋙ torsionCongruenceGroups 𝔪 M
local notation "λcovers" => cmHarrisPointCountLambdaCovers Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam v
local notation "λcover" r:arg => (λcovers).action r
local notation "λmodel" r:arg => cmHarrisPointCountLambdaCoverModelIso Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam v r

/-- The deck group of the common cover of the Hecke intersection. -/
abbrev cmHarrisPointCountHeckeFrameGroup (r : ℕᵒᵖ) :=
  (W).obj.subgroup ⧸ (N r).obj.subgroup.subgroupOf (W).obj.subgroup

local notation "Γ" r:arg => cmHarrisPointCountHeckeFrameGroup Kp U ρ ℓ lam g r

/-- The common Hecke cover at coefficient index `r` on the point-count trait. -/
abbrev cmHarrisPointCountHeckeFrameCover (r : ℕᵒᵖ) : Action (Z).Etale (Γ r) :=
  cmHarrisPointCountNormalCover hRep v Kp hEtale dualityNaturality existence geometry hGen q
    hRigid (Nle r)

local notation "frame" r:arg => cmHarrisPointCountHeckeFrameCover Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v r
local notation "frameModel" r:arg => cmHarrisPointCountNormalCoverModelIso hRep v Kp hEtale
  dualityNaturality existence geometry hGen q hRigid (Nle r)
local notation "frameOver" r:arg => cmHarrisPointCountNormalCoverModelIso_over hRep v Kp hEtale
  dualityNaturality existence geometry hGen q hRigid (Nle r)

theorem cmHarrisPointCountHeckeFrameCover_isFiniteGeometricTorsor (r : ℕᵒᵖ) :
    IsFiniteGeometricTorsor Z (frame r) :=
  cmHarrisPointCountNormalCover_isFiniteGeometricTorsor hRep v Kp hEtale dualityNaturality
    existence geometry hGen q hRigid (Nle r)

private def quotientEquiv (r : ℕᵒᵖ) :
    U.obj.subgroup ⧸ (Uλ r).obj.subgroup.subgroupOf U.obj.subgroup ≃* (groups).obj r :=
  QuotientGroup.quotientMulEquivOfEq (cmHarrisTameLambdaLevel_subgroupOf Kp U ρ ℓ lam (r.unop + 1))

/-- The forgetting leg gives the left coefficient frame quotient map. -/
def cmHarrisPointCountHeckeLeftFrameGroupHom (r : ℕᵒᵖ) : Γ r →* (groups).obj r :=
  (quotientEquiv Kp U ρ ℓ lam r).toMonoidHom.comp
    (heckeLeftQuotientHom (V₁ := (Uλ r).obj) (V₂ := (Uλ r).obj) g)

/-- The transporter leg gives the right coefficient frame quotient map. -/
def cmHarrisPointCountHeckeRightFrameGroupHom (r : ℕᵒᵖ) : Γ r →* (groups).obj r :=
  (quotientEquiv Kp U ρ ℓ lam r).toMonoidHom.comp
    (heckeRightQuotientHom (V₁ := (Uλ r).obj) (V₂ := (Uλ r).obj) g)

omit [IsCMField F] in
@[simp] theorem cmHarrisPointCountHeckeLeftFrameGroupHom_mk (r : ℕᵒᵖ) (k : (W).obj.subgroup) :
    cmHarrisPointCountHeckeLeftFrameGroupHom Kp U ρ ℓ lam g r (QuotientGroup.mk k) =
      QuotientGroup.mk (heckeLeftSubgroupHom U.obj U.obj g k) := rfl

omit [IsCMField F] in
@[simp] theorem cmHarrisPointCountHeckeRightFrameGroupHom_mk (r : ℕᵒᵖ) (k : (W).obj.subgroup) :
    cmHarrisPointCountHeckeRightFrameGroupHom Kp U ρ ℓ lam g r (QuotientGroup.mk k) =
      QuotientGroup.mk (heckeRightSubgroupHom U.obj U.obj g k) := rfl

/-- A represented fine level arrow, followed by its identification with the
coefficient cover, gives a lift from the common frame model. -/
def cmHarrisPointCountHeckeFrameLift (r : ℕᵒᵖ) (a : N r ⟶ Uλ r) :
    ((models).obj (N r)).left ⟶ ((λcover r).V).left :=
  ((models).map a).left ≫ (λmodel r).inv

local notation "lift" r:arg a:arg => cmHarrisPointCountHeckeFrameLift Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v r a

/-- A square of level arrows gives a square of the represented frame projections. -/
theorem cmHarrisPointCountHeckeFrameLift_over (r : ℕᵒᵖ) (a : N r ⟶ Uλ r) (b : W ⟶ U)
    (hab : a ≫ cmSmallTameInclusion (Uλle r) = cmSmallTameInclusion (Nle r) ≫ b) :
    lift r a ≫ (λcover r).V.hom = ((models).map (cmSmallTameInclusion (Nle r))).left ≫
      ((models).map b).left := by
  change (((models).map a).left ≫ (λmodel r).inv) ≫ ((λcovers).obj.obj r).hom = _
  rw [Category.assoc, ← cmHarrisPointCountLambdaCoverModelIso_over Kp hRep hEtale
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam v r, Iso.inv_hom_id_assoc]
  change ((models).map a).left ≫ ((models).map (cmSmallTameInclusion (Uλle r))).left = _
  rw [← Over.comp_left, ← Over.comp_left, ← Functor.map_comp, ← Functor.map_comp, hab]

local notation "frameMap" r:arg a:arg => (frameModel r).hom ≫ lift r a

private theorem frameMap_over (r : ℕᵒᵖ) (a : N r ⟶ Uλ r) (b : W ⟶ U)
    (hab : a ≫ cmSmallTameInclusion (Uλle r) = cmSmallTameInclusion (Nle r) ≫ b) :
    (frameMap r a) ≫ (λcover r).V.hom = (frame r).V.hom ≫ ((models).map b).left := by
  rw [Category.assoc, cmHarrisPointCountHeckeFrameLift_over Kp hRep hEtale dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam g v r a b hab, ← Category.assoc, frameOver r]

local notation "deck" r:arg k:arg =>
  ObjectProperty.homMk (normalInverseArrow (W).obj (N r).obj (Nle r) k)
local notation "λdeck" r:arg k:arg =>
  ObjectProperty.homMk (normalInverseArrow U.obj (Uλ r).obj (Uλle r) k)

private theorem frameMap_equivariant (r : ℕᵒᵖ) (a : N r ⟶ Uλ r)
    (φ : Γ r →* (groups).obj r) (κ : (W).obj.subgroup →* U.obj.subgroup)
    (hφ : ∀ k : (W).obj.subgroup, φ (QuotientGroup.mk k) = QuotientGroup.mk (κ k))
    (hdeck : ∀ k : (W).obj.subgroup, deck r k ≫ a = a ≫ λdeck r (κ k))
    (γ : Γ r) :
    ((frame r).ρ γ).asHom.left ≫ (frameMap r a) =
      (frameMap r a) ≫ ((λcover r).ρ (φ γ)).asHom.left := by
  induction γ using QuotientGroup.induction_on with
  | H k =>
    rw [hφ]
    apply (cancel_mono (λmodel r).hom).mp
    change ((frame r).ρ (QuotientGroup.mk k)).asHom.left ≫
        ((frameModel r).hom ≫ ((models).map a).left ≫ (λmodel r).inv) ≫ (λmodel r).hom =
      ((frameModel r).hom ≫ ((models).map a).left ≫ (λmodel r).inv) ≫
        ((λcovers).ρ r (QuotientGroup.mk (κ k))).asHom.left ≫ (λmodel r).hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [cmHarrisPointCountLambdaCoverModelIso_deck Kp hRep hEtale dualityNaturality
      existence geometry hGen q hRigid U ρ ℓ lam v r (κ k), Iso.inv_hom_id_assoc]
    rw [← Category.assoc (((frame r).ρ (QuotientGroup.mk k)).asHom.left),
      cmHarrisPointCountNormalCoverModelIso_deck hRep v Kp hEtale dualityNaturality
        existence geometry hGen q hRigid (Nle r) k, Category.assoc]
    change (frameModel r).hom ≫ ((models).map (deck r k)).left ≫ ((models).map a).left =
      (frameModel r).hom ≫ ((models).map a).left ≫ ((models).map (λdeck r (κ k))).left
    rw [← Over.comp_left, ← Over.comp_left, ← Functor.map_comp, ← Functor.map_comp, hdeck]

private def framePullbackMap (r : ℕᵒᵖ) (a : N r ⟶ Uλ r) (b : W ⟶ U)
    (hab : a ≫ cmSmallTameInclusion (Uλle r) = cmSmallTameInclusion (Nle r) ≫ b) :
    (frame r).V ⟶ ((etaleTorsorPullbackFunctor ((models).map b).left ((groups).obj r)).obj
      (λcover r)).V :=
  MorphismProperty.Over.homMk (pullback.lift (frameMap r a) (frame r).V.hom
    (frameMap_over Kp hRep hEtale dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v
      r a b hab)) (pullback.lift_snd _ _ _)

local notation "pullbackMap" r:arg a:arg b:arg hab:arg => framePullbackMap Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v r a b hab

private theorem framePullbackMap_equivariant (r : ℕᵒᵖ) (a : N r ⟶ Uλ r) (b : W ⟶ U)
    (hab : a ≫ cmSmallTameInclusion (Uλle r) = cmSmallTameInclusion (Nle r) ≫ b)
    (φ : Γ r →* (groups).obj r) (κ : (W).obj.subgroup →* U.obj.subgroup)
    (hφ : ∀ k : (W).obj.subgroup, φ (QuotientGroup.mk k) = QuotientGroup.mk (κ k))
    (hdeck : ∀ k : (W).obj.subgroup, deck r k ≫ a = a ≫ λdeck r (κ k)) (γ : Γ r) :
    ((frame r).ρ γ).asHom ≫ pullbackMap r a b hab =
      pullbackMap r a b hab ≫
        (((etaleTorsorPullbackFunctor ((models).map b).left ((groups).obj r)).obj
          (λcover r)).ρ (φ γ)).asHom := by
  let baseMap := ((models).map b).left
  let source := (frame r).ρ γ
  let pulledBack := (etaleTorsorPullbackFunctor baseMap ((groups).obj r)).obj (λcover r)
  let target := pulledBack.ρ (φ γ)
  let m := (pullbackMap r a b hab).left
  let p₁ := pullback.fst (λcover r).V.hom baseMap
  let p₂ := pullback.snd (λcover r).V.hom baseMap
  have hm₁ : m ≫ p₁ = frameMap r a := pullback.lift_fst _ _ _
  have hm₂ : m ≫ p₂ = (frame r).V.hom := pullback.lift_snd _ _ _
  apply MorphismProperty.Over.Hom.ext
  change source.asHom.left ≫ m = m ≫ target.asHom.left
  apply pullback.hom_ext
  · change (source.asHom.left ≫ m) ≫ p₁ = (m ≫ target.asHom.left) ≫ p₁
    have ht : target.asHom.left ≫ p₁ = p₁ ≫ ((λcover r).ρ (φ γ)).asHom.left :=
      etaleTorsorPullbackFunctor_ρ_fst baseMap (λcover r) (φ γ)
    rw [Category.assoc, Category.assoc, hm₁, ht, ← Category.assoc m, hm₁]
    exact frameMap_equivariant Kp hRep hEtale dualityNaturality existence geometry hGen q
      hRigid U ρ ℓ lam g v r a φ κ hφ hdeck γ
  · change (source.asHom.left ≫ m) ≫ p₂ = (m ≫ target.asHom.left) ≫ p₂
    have ht : target.asHom.left ≫ p₂ = p₂ :=
      etaleTorsorPullbackFunctor_ρ_snd baseMap (λcover r) (φ γ)
    rw [Category.assoc, Category.assoc, ht, hm₂]
    exact MorphismProperty.Over.w source.asHom

local notation "leftFine" r:arg => cmSmallTameHeckeLeft (Uλ r) g
local notation "rightFine" r:arg => cmSmallTameHeckeRight (Uλ r) g
local notation "leftBase" => cmSmallTameHeckeLeft U g
local notation "rightBase" => cmSmallTameHeckeRight U g
local notation "φleft" r:arg => cmHarrisPointCountHeckeLeftFrameGroupHom Kp U ρ ℓ lam g r
local notation "φright" r:arg => cmHarrisPointCountHeckeRightFrameGroupHom Kp U ρ ℓ lam g r

omit [IsCMField F] in
theorem cmHarrisPointCountHeckeLeftFrameSquare (r : ℕᵒᵖ) :
    leftFine r ≫ cmSmallTameInclusion (Uλle r) = cmSmallTameInclusion (Nle r) ≫ leftBase := by
  apply ObjectProperty.hom_ext
  exact heckeLeft_refinement g (Uλle r) (Uλle r)

omit [IsCMField F] in
theorem cmHarrisPointCountHeckeRightFrameSquare (r : ℕᵒᵖ) :
    rightFine r ≫ cmSmallTameInclusion (Uλle r) = cmSmallTameInclusion (Nle r) ≫ rightBase := by
  apply ObjectProperty.hom_ext
  exact heckeRight_refinement g (Uλle r) (Uλle r)

/-- The equivariant lift into the coefficient cover pulled back by the forgetting leg. -/
def cmHarrisPointCountHeckeLeftFrameMap (r : ℕᵒᵖ) :
    frame r ⟶ (Action.res (Z).Etale (φleft r)).obj
      ((etaleTorsorPullbackFunctor ((models).map leftBase).left ((groups).obj r)).obj (λcover r)) := by
  let ha := cmHarrisPointCountHeckeLeftFrameSquare Kp U ρ ℓ lam g r
  refine ⟨pullbackMap r (leftFine r) leftBase ha, ?_⟩
  refine framePullbackMap_equivariant Kp hRep hEtale dualityNaturality existence geometry hGen q
    hRigid U ρ ℓ lam g v r (leftFine r) leftBase ha (φleft r) (heckeLeftSubgroupHom U.obj U.obj g)
    (cmHarrisPointCountHeckeLeftFrameGroupHom_mk Kp U ρ ℓ lam g r) ?_
  intro k
  apply ObjectProperty.hom_ext
  exact heckeLeft_normalInverseArrow g (Uλle r) (Uλle r) k

/-- The equivariant lift into the coefficient cover pulled back by the transporter leg. -/
def cmHarrisPointCountHeckeRightFrameMap (r : ℕᵒᵖ) :
    frame r ⟶ (Action.res (Z).Etale (φright r)).obj
      ((etaleTorsorPullbackFunctor ((models).map rightBase).left ((groups).obj r)).obj (λcover r)) := by
  let ha := cmHarrisPointCountHeckeRightFrameSquare Kp U ρ ℓ lam g r
  refine ⟨pullbackMap r (rightFine r) rightBase ha, ?_⟩
  refine framePullbackMap_equivariant Kp hRep hEtale dualityNaturality existence geometry hGen q
    hRigid U ρ ℓ lam g v r (rightFine r) rightBase ha (φright r) (heckeRightSubgroupHom U.obj U.obj g)
    (cmHarrisPointCountHeckeRightFrameGroupHom_mk Kp U ρ ℓ lam g r) ?_
  intro k
  apply ObjectProperty.hom_ext
  exact heckeRight_normalInverseArrow g (Uλle r) (Uλle r) k

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
