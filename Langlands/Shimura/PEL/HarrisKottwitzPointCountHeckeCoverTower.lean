import Langlands.Shimura.PEL.HarrisKottwitzPointCountHeckeCovers
import Langlands.Shimura.Coefficients.VaryingSystemGroupCoverChange
import Langlands.Shimura.Coefficients.EtaleTorsorPullbackCoherence

/-! # Congruence transitions for the common tame Hecke covers -/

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

local notation "Γ" r:arg => cmHarrisPointCountHeckeFrameGroup Kp U ρ ℓ lam g r
local notation "frame" r:arg => cmHarrisPointCountHeckeFrameCover Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v r
local notation "frameModel" r:arg => cmHarrisPointCountNormalCoverModelIso hRep v Kp hEtale
  dualityNaturality existence geometry hGen q hRigid (Nle r)
local notation "frameOver" r:arg => cmHarrisPointCountNormalCoverModelIso_over hRep v Kp hEtale
  dualityNaturality existence geometry hGen q hRigid (Nle r)
local notation "leftFine" r:arg => cmSmallTameHeckeLeft (Uλ r) g
local notation "rightFine" r:arg => cmSmallTameHeckeRight (Uλ r) g
local notation "leftBase" => cmSmallTameHeckeLeft U g
local notation "rightBase" => cmSmallTameHeckeRight U g
local notation "φleft" r:arg => cmHarrisPointCountHeckeLeftFrameGroupHom Kp U ρ ℓ lam g r
local notation "φright" r:arg => cmHarrisPointCountHeckeRightFrameGroupHom Kp U ρ ℓ lam g r

local notation "shift" => cmGeometricExponentShift 1
local notation "levels" => cmHarrisTameLambdaLevels Kp U ρ ℓ lam
local notation "lambdaStep" f:arg => (levels).map ((shift).map f)

omit [IsCMField F] in
private theorem lambdaLevel_le {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (Uλ i).obj.subgroup ≤ (Uλ j).obj.subgroup := by
  intro k hk
  have h := (lambdaStep f).hom.respects k hk
  change (1 : TameGroup D p)⁻¹ * k * 1 ∈ (Uλ j).obj.subgroup at h
  simpa only [inv_one, one_mul, mul_one] using h

omit [IsCMField F] in
private theorem frameLevel_le {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (N i).obj.subgroup ≤ (N j).obj.subgroup :=
  heckeLevel_le g (lambdaLevel_le Kp U ρ ℓ lam f) (lambdaLevel_le Kp U ρ ℓ lam f)

local notation "frameStep" f:arg => cmSmallTameInclusion (frameLevel_le Kp U ρ ℓ lam g f)

omit [IsCMField F] in
private theorem frameStep_forget {i j : ℕᵒᵖ} (f : i ⟶ j) :
    frameStep f ≫ cmSmallTameInclusion (Nle j) = cmSmallTameInclusion (Nle i) := by
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  exact mul_one 1

omit [IsCMField F] in
private theorem frameStep_comp {i j k : ℕᵒᵖ} (f : i ⟶ j) (a : j ⟶ k) :
    frameStep (f ≫ a) = frameStep f ≫ frameStep a := by
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  exact (mul_one 1).symm

private def normalQuotientTower {G : Type} [Group G] (J : ℕᵒᵖ → Subgroup G)
    [∀ i, (J i).Normal] (h : ∀ {i j : ℕᵒᵖ}, (i ⟶ j) → J i ≤ J j) :
    ℕᵒᵖ ⥤ GrpCat.{0} where
  obj r := GrpCat.of (G ⧸ J r)
  map f := GrpCat.ofHom (QuotientGroup.map _ _ (MonoidHom.id _) (h f))
  map_id r := by
    apply GrpCat.hom_ext
    exact QuotientGroup.map_id _ (h (𝟙 r))
  map_comp f a := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | H k => rfl

/-- The deck groups of the common Hecke covers, with projection induced by
    the identity on the coarse Hecke intersection. -/
def cmHarrisPointCountHeckeFrameGroups : ℕᵒᵖ ⥤ GrpCat.{0} :=
  normalQuotientTower (fun r => (N r).obj.subgroup.subgroupOf (W).obj.subgroup)
    (fun f _ hk => frameLevel_le Kp U ρ ℓ lam g f hk)

local notation "frameGroups" => cmHarrisPointCountHeckeFrameGroups Kp U ρ ℓ lam g

omit [IsCMField F] in
private theorem frameGroups_map_mk {i j : ℕᵒᵖ} (f : i ⟶ j) (k : (W).obj.subgroup) :
    ((frameGroups).map f).hom (QuotientGroup.mk k) = QuotientGroup.mk k := rfl

/-- On the forgetting side, the homomorphisms induced by the inclusion of the
    Hecke intersection into the base level commute with quotient projection. -/
def cmHarrisPointCountHeckeLeftFrameGroupMap : frameGroups ⟶ groups where
  app r := GrpCat.ofHom (φleft r)
  naturality i j f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | H k =>
      change (φleft j) (((frameGroups).map f).hom (QuotientGroup.mk k)) =
        ((groups).map f).hom ((φleft i) (QuotientGroup.mk k))
      simp only [frameGroups_map_mk, cmHarrisPointCountHeckeLeftFrameGroupHom_mk]; rfl

/-- Conjugation on the transporter side commutes with quotient projection. -/
def cmHarrisPointCountHeckeRightFrameGroupMap : frameGroups ⟶ groups where
  app r := GrpCat.ofHom (φright r)
  naturality i j f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | H k =>
      change (φright j) (((frameGroups).map f).hom (QuotientGroup.mk k)) =
        ((groups).map f).hom ((φright i) (QuotientGroup.mk k))
      simp only [frameGroups_map_mk, cmHarrisPointCountHeckeRightFrameGroupHom_mk]; rfl

local notation "stepModel" f:arg => ((models).map (frameStep f)).left

private def frameTransition {i j : ℕᵒᵖ} (f : i ⟶ j) : (frame i).V ⟶ (frame j).V :=
  MorphismProperty.Over.homMk ((frameModel i).hom ≫ stepModel f ≫ (frameModel j).inv) (by
    rw [← frameOver j]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Over.comp_left, ← Functor.map_comp, frameStep_forget Kp U ρ ℓ lam g f, frameOver i])

local notation "transition" f:arg => frameTransition Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v f

@[reassoc]
private theorem transition_model {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (transition f).left ≫ (frameModel j).hom = (frameModel i).hom ≫ stepModel f := by
  change ((frameModel i).hom ≫ stepModel f ≫ (frameModel j).inv) ≫ (frameModel j).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def frameTower : ℕᵒᵖ ⥤ (Z).Etale where
  obj r := (frame r).V
  map f := transition f
  map_id r := by
    apply MorphismProperty.Over.Hom.ext
    change (transition (𝟙 r)).left = 𝟙 _
    apply (cancel_mono (frameModel r).hom).mp
    rw [transition_model (f := 𝟙 r)]
    have he : frameStep (𝟙 r) = 𝟙 (N r) := by
      apply ObjectProperty.hom_ext
      apply CompactOpenLevel.Arrow.ext
      rfl
    rw [he, (models).map_id]
    change (frameModel r).hom ≫ 𝟙 _ = 𝟙 _ ≫ (frameModel r).hom
    simp only [Category.comp_id, Category.id_comp]
  map_comp {i j k} f a := by
    apply MorphismProperty.Over.Hom.ext
    change (transition (f ≫ a)).left = (transition f).left ≫ (transition a).left
    apply (cancel_mono (frameModel k).hom).mp
    rw [transition_model (f := f ≫ a), Category.assoc, transition_model (f := a),
      transition_model_assoc (f := f)]
    rw [← Over.comp_left, ← Functor.map_comp, frameStep_comp Kp U ρ ℓ lam g f a]

local notation "deckArrow" r:arg k:arg => (ObjectProperty.homMk
  (normalInverseArrow (W).obj (N r).obj (Nle r) k) : N r ⟶ N r)

@[reassoc]
private theorem frameModel_deck (r : ℕᵒᵖ) (k : (W).obj.subgroup) :
    ((frame r).ρ (QuotientGroup.mk k)).asHom.left ≫ (frameModel r).hom =
      (frameModel r).hom ≫ ((models).map (deckArrow r k)).left :=
  cmHarrisPointCountNormalCoverModelIso_deck hRep v Kp hEtale dualityNaturality existence
    geometry hGen q hRigid (Nle r) k

omit [IsCMField F] in
private theorem frameStep_deck {i j : ℕᵒᵖ} (f : i ⟶ j) (k : (W).obj.subgroup) :
    deckArrow i k ≫ frameStep f = frameStep f ≫ deckArrow j k := by
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  change k.1⁻¹ * (1 : TameGroup D p) = 1 * k.1⁻¹
  simp only [mul_one, one_mul]

private theorem frameTransition_equivariant {i j : ℕᵒᵖ} (f : i ⟶ j) (x : Γ i) :
    ((frame i).ρ x).asHom ≫ transition f =
      transition f ≫ ((frame j).ρ (((frameGroups).map f).hom x)).asHom := by
  induction x using QuotientGroup.induction_on with
  | H k =>
    apply MorphismProperty.Over.Hom.ext
    change ((frame i).ρ (QuotientGroup.mk k)).asHom.left ≫ (transition f).left =
      (transition f).left ≫ ((frame j).ρ (((frameGroups).map f).hom (QuotientGroup.mk k))).asHom.left
    rw [frameGroups_map_mk]
    apply (cancel_mono (frameModel j).hom).mp
    simp only [Category.assoc, transition_model, transition_model_assoc,
      frameModel_deck, frameModel_deck_assoc]
    rw [← Over.comp_left, ← Over.comp_left, ← Functor.map_comp, ← Functor.map_comp,
      frameStep_deck Kp U ρ ℓ lam g f k]

/-- The common covers form an equivariant diagram on the point-count model
    of the Hecke intersection. The transitions forget tame level. -/
def cmHarrisPointCountHeckeFrameCovers : EquivariantDiagram frameGroups (Z).Etale where
  obj := frameTower Kp hRep hEtale dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v
  ρ r := (frame r).ρ
  comm := frameTransition_equivariant Kp hRep hEtale dualityNaturality existence geometry
    hGen q hRigid U ρ ℓ lam g v

local notation "frameCovers" => cmHarrisPointCountHeckeFrameCovers Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "leftGroupMap" => cmHarrisPointCountHeckeLeftFrameGroupMap Kp U ρ ℓ lam g
local notation "rightGroupMap" => cmHarrisPointCountHeckeRightFrameGroupMap Kp U ρ ℓ lam g
local notation "baseMap" b:arg => ((models).map b).left
local notation "pulledCovers" b:arg => (etaleTorsorDiagramPullback (baseMap b) groups).obj (λcovers)
local notation "leftMap" r:arg => cmHarrisPointCountHeckeLeftFrameMap Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v r
local notation "rightMap" r:arg => cmHarrisPointCountHeckeRightFrameMap Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v r

private theorem lambdaTransition_model {i j : ℕᵒᵖ} (f : i ⟶ j) :
    ((λcovers).obj.map f).left ≫ (λmodel j).hom =
      (λmodel i).hom ≫ ((models).map (lambdaStep f)).left :=
  cmHarrisPointCountLambdaCoverModelIso_transition Kp hRep hEtale dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam v f

private theorem frameMap_natural {b : W ⟶ U} (fine : ∀ r : ℕᵒᵖ, N r ⟶ Uλ r)
    (a : ∀ r : ℕᵒᵖ, (frame r).V ⟶ (etaleObjectPullback (baseMap b)).obj (λcover r).V)
    (ha : ∀ r, (a r).left ≫ pullback.fst (λcover r).V.hom (baseMap b) =
      (frameModel r).hom ≫ ((models).map (fine r)).left ≫ (λmodel r).inv)
    {i j : ℕᵒᵖ} (f : i ⟶ j) (hf : frameStep f ≫ fine j = fine i ≫ lambdaStep f) :
    transition f ≫ a j = a i ≫ (etaleObjectPullback (baseMap b)).map ((λcovers).obj.map f) := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change ((transition f).left ≫ (a j).left) ≫ pullback.fst (λcover j).V.hom (baseMap b) =
      ((a i).left ≫ ((etaleObjectPullback (baseMap b)).map ((λcovers).obj.map f)).left) ≫ _
    have hp : ((etaleObjectPullback (baseMap b)).map ((λcovers).obj.map f)).left ≫
        pullback.fst (λcover j).V.hom (baseMap b) =
        pullback.fst (λcover i).V.hom (baseMap b) ≫ ((λcovers).obj.map f).left :=
      etaleObjectPullback_map_fst (baseMap b) ((λcovers).obj.map f)
    simp only [Category.assoc, hp, ha j, reassoc_of% (ha i)]
    apply (cancel_mono (λmodel j).hom).mp
    have ht := transition_model Kp hRep hEtale dualityNaturality existence geometry
      hGen q hRigid U ρ ℓ lam g v f
    have hl := lambdaTransition_model Kp hRep hEtale dualityNaturality existence geometry
      hGen q hRigid U ρ ℓ lam v f
    have hmap : stepModel f ≫ ((models).map (fine j)).left =
        ((models).map (fine i)).left ≫ ((models).map (lambdaStep f)).left := by
      rw [← Over.comp_left, ← Over.comp_left, ← Functor.map_comp, ← Functor.map_comp, hf]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hl, Iso.inv_hom_id_assoc,
      reassoc_of% ht, hmap]
  · change ((transition f).left ≫ (a j).left) ≫ pullback.snd (λcover j).V.hom (baseMap b) =
      ((a i).left ≫ ((etaleObjectPullback (baseMap b)).map ((λcovers).obj.map f)).left) ≫ _
    have hp : ((etaleObjectPullback (baseMap b)).map ((λcovers).obj.map f)).left ≫
        pullback.snd (λcover j).V.hom (baseMap b) = pullback.snd (λcover i).V.hom (baseMap b) :=
      etaleObjectPullback_map_snd (baseMap b) ((λcovers).obj.map f)
    have ha' (r : ℕᵒᵖ) : (a r).left ≫ pullback.snd (λcover r).V.hom (baseMap b) =
        (frame r).V.hom := (a r).w
    have ht : (transition f).left ≫ (frame j).V.hom = (frame i).V.hom := (transition f).w
    simp only [Category.assoc, hp, ha', ht]

/-- The forgetting frame maps assemble into an equivariant morphism of towers. -/
def cmHarrisPointCountHeckeLeftFrameMaps :
    frameCovers ⟶ (EquivariantDiagram.groupRestriction (Z).Etale leftGroupMap).obj
      (pulledCovers leftBase) where
  hom :=
    { app r := (leftMap r).hom
      naturality i j f := by
        refine frameMap_natural Kp hRep hEtale dualityNaturality existence geometry
          hGen q hRigid U ρ ℓ lam g v (b := leftBase) (fun r => leftFine r)
          (fun r => (leftMap r).hom) ?_ f ?_
        · intro r
          rw [← Category.assoc]
          apply pullback.lift_fst
        · apply ObjectProperty.hom_ext
          apply CompactOpenLevel.Arrow.ext
          rfl }
  comm r k := (leftMap r).comm k

/-- The transporter frame maps assemble into an equivariant morphism of towers. -/
def cmHarrisPointCountHeckeRightFrameMaps :
    frameCovers ⟶ (EquivariantDiagram.groupRestriction (Z).Etale rightGroupMap).obj
      (pulledCovers rightBase) where
  hom :=
    { app r := (rightMap r).hom
      naturality i j f := by
        refine frameMap_natural Kp hRep hEtale dualityNaturality existence geometry
          hGen q hRigid U ρ ℓ lam g v (b := rightBase) (fun r => rightFine r)
          (fun r => (rightMap r).hom) ?_ f ?_
        · intro r
          rw [← Category.assoc]
          apply pullback.lift_fst
        · apply ObjectProperty.hom_ext
          apply CompactOpenLevel.Arrow.ext
          change (1 : TameGroup D p) * g = g * 1
          simp only [one_mul, mul_one] }
  comm r k := (rightMap r).comm k

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
