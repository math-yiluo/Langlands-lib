import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRepresentativeLimit
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardOrbitConullChart
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionTwist
import Langlands.Representation.Plancherel.DynamicCommonLeviCompactBaseChange
import Langlands.Representation.Plancherel.RationalUnitaryCharacterIso

/-! # Regularity at the trivial parameter on almost every orbit representative -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open DynamicOppositeStandardIntertwining (normCharacters parameterScheme)

/-! ### Identifications of unitary character groups -/

section CharacterCharts

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
  {p : SemistandardSpectralIndex i} {hG : IsConnectedReductive G}
  (model : LeviModel p) (r : CocharacterPresentation hG p)

local instance chartModelAffineHom : IsAffineHom model.scheme.X.hom :=
  model.reductive.isAffineHom
local instance chartModelAffine : IsAffine model.scheme.X.left :=
  isAffine_of_isAffineHom model.scheme.X.hom
local instance chartModelSmooth : Smooth model.scheme.X.hom := model.reductive.smooth
local instance chartModelFiniteType : LocallyOfFiniteType model.scheme.X.hom := inferInstance
local instance chartModelTopology : TopologicalSpace (rationalPoints model.scheme) :=
  rationalPointTopology F model.scheme.X

set_option hygiene false in
local notation "e₀" => unitaryUnramifiedCharactersHomeomorph model.pointHomeomorph
  (fun ψ => (rationalNormCharacters model.scheme ψ).toMul)

set_option maxHeartbeats 700000 in
/-- Restriction along the Levi model isomorphism, `SourceDensity.characterRestrict`, as an
isomorphism of topological groups from the unitary unramified characters of the intrinsic Levi
onto those of the Levi of the presenting cocharacter. -/
def characterRestrictEquiv :
    unitaryUnramifiedCharacters model.normCharacters ≃ₜ*
      unitaryUnramifiedCharacters (normCharacters r.hom) where
  toFun := SourceDensity.characterRestrict model r
  invFun z := (e₀) (rationalUnitaryUnramifiedCharacterRestrict
    (SourceDensity.parameterIso model r).inv z)
  left_inv z := by
    change (e₀) (rationalUnitaryUnramifiedCharacterRestrict (SourceDensity.parameterIso model r).inv
      (rationalUnitaryUnramifiedCharacterRestrict (SourceDensity.parameterIso model r).hom
        ((e₀).symm z))) = z
    have he :
        rationalUnitaryUnramifiedCharacterRestrict (SourceDensity.parameterIso model r).inv
          (rationalUnitaryUnramifiedCharacterRestrict (SourceDensity.parameterIso model r).hom
            ((e₀).symm z)) = (e₀).symm z := by
      apply Subtype.ext
      apply ContinuousMonoidHom.ext
      intro x
      change ((e₀).symm z).val ((x ≫ (SourceDensity.parameterIso model r).inv.hom.hom) ≫
        (SourceDensity.parameterIso model r).hom.hom.hom) = ((e₀).symm z).val x
      simp only [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom,
        Category.comp_id]
    rw [he]
    exact (e₀).apply_symm_apply z
  right_inv z := by
    change rationalUnitaryUnramifiedCharacterRestrict (SourceDensity.parameterIso model r).hom
      ((e₀).symm ((e₀) (rationalUnitaryUnramifiedCharacterRestrict
        (SourceDensity.parameterIso model r).inv z))) = z
    rw [ContinuousMulEquiv.symm_apply_apply]
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    intro x
    change z.val ((x ≫ (SourceDensity.parameterIso model r).hom.hom.hom) ≫
      (SourceDensity.parameterIso model r).inv.hom.hom) = z.val x
    simp only [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom,
      Category.comp_id]
  map_mul' := map_mul (SourceDensity.characterRestrict model r)
  continuous_toFun := (SourceDensity.characterRestrict model r).continuous
  continuous_invFun := (e₀).continuous.comp
    (rationalUnitaryUnramifiedCharacterRestrict (SourceDensity.parameterIso model r).inv).continuous

omit [LocallyOfFiniteType G.X.hom] in
theorem characterRestrictEquiv_apply (z : unitaryUnramifiedCharacters model.normCharacters) :
    characterRestrictEquiv model r z = SourceDensity.characterRestrict model r z := rfl

end CharacterCharts

section ConjugateChart

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (g : RationalPoint F G.X)

/-- `ActualConjugateLeviV3.unitaryConjugateParameter` as an isomorphism of topological groups:
the transport of unitary unramified characters through the conjugation isomorphism of the
parameter schemes. -/
def unitaryConjugateEquiv :
    unitaryUnramifiedCharacters (normCharacters χ) ≃ₜ*
      unitaryUnramifiedCharacters (normCharacters (χ ≫ (G.innerIso g).hom)) :=
  rationalUnitaryCharacterIso (parameterConjugationIso χ g)

omit [LocallyOfFiniteType G.X.hom] in
theorem unitaryConjugateEquiv_apply (z : unitaryUnramifiedCharacters (normCharacters χ)) :
    unitaryConjugateEquiv χ g z = ActualConjugateLeviV3.unitaryConjugateParameter χ g z := rfl

end ConjugateChart

/-! ### Equivalences of inducing objects -/

section Equivalences

variable {M : Type u} [Group M] [TopologicalSpace M]

/-- A twist by the trivial character is the identity on the carrier. -/
def twistEquivOfEqOne (A : SmoothRep.{0, u, uV} ℂ M) (α : M →* ℂˣ)
    (hα : IsOpen (α.ker : Set M)) (h : α = 1) :
    (A.twist α hα).representation.Equiv A.representation :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ A) fun m => by
    ext v
    change (α m : ℂ) • A.representation m v = A.representation m v
    rw [h, MonoidHom.one_apply, Units.val_one, one_smul]

end Equivalences

/-! ### Transport of regularity along the twisting chart -/

open WeylOrbits WeylSections InvariantComparison
open DynamicCommonLeviComposition
open DynamicOppositeStandardIntertwining (radical_isClosed)
open ActualCommonLeviV3 (unitaryParameter)
open ActualConjugateLeviCoherence (LeviNormalization)
open ActualConjugateLeviV3 (unitaryConjugateParameter)
open ActualCommonLeviTensor (twistObject dualTwistEquiv)
open UnramifiedOperatorFamily
open Langlands.Induction

open private oppositeIndex oppositeParabolic
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  ActualCommonLeviV3.leviLocallyCompact

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu

variable {t : Theta} {q : SemistandardSpectralIndex i}
  (n : C.Lift t q) (hi : IsMaximalSplitTorus i)

set_option hygiene false in
local notation "r" => C.presentation t.1
set_option hygiene false in
local notation "r'" => C.presentation q
set_option hygiene false in
local notation "K" => (d t.1).compact
set_option hygiene false in
local notation "hK" => (d t.1).isCompact
set_option hygiene false in
local notation "hP" => C.centralizer_le t.1
set_option hygiene false in
local notation "g" => (compactPoint hP K n : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => ((r).hom ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "zg" => unitaryConjugateParameter (r).hom g 1
set_option hygiene false in
local notation "z" => unitaryParameter χg zg
set_option hygiene false in
local notation "BgOf" A:max =>
  conjugateRepresentation (r).hom g (WeylComparison.dynamicInducing r (A).val.obj)
set_option hygiene false in
local notation "Pbar" => oppositeParabolic C n
set_option hygiene false in
local notation "P'" => WeylComparison.targetParabolic r r' (d t.1) (d q) hP n (C.sameCompact t.1 q)
set_option hygiene false in
local notation "hδ" => squaredModulus_of_centralSplitTorusCharacter χg i
  (C.presentation (oppositeIndex r')).cocharacter (Pbar).centralizer_eq
  (r').cocharacter (P').centralizer_eq centralSplitTorusCharacter hG hi
set_option hygiene false in
local notation "hδ'" => squaredModulus_of_centralSplitTorusCharacter χg i
  (r').cocharacter (P').centralizer_eq (C.presentation (oppositeIndex r')).cocharacter
  (Pbar).centralizer_eq centralSplitTorusCharacter hG hi
set_option hygiene false in
local notation "Domain" => pairFullDomainRegion χg K hK
  (Pbar).cocharacter (Pbar).centralizer_eq (P').cocharacter
set_option hygiene false in
local notation "ReverseDomain" => pairFullDomainRegion χg K hK
  (P').cocharacter (P').centralizer_eq (Pbar).cocharacter
set_option hygiene false in
local notation "Operator" => DynamicCommonLeviCompact.compactFamily χg hG K hK
  (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa
  (P').cocharacter (P').centralizer_eq (P').iwasawa hδ
set_option hygiene false in
local notation "ReverseOperator" => DynamicCommonLeviCompact.compactFamily χg hG K hK
  (P').cocharacter (P').centralizer_eq (P').iwasawa
  (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa hδ'

/-- The conjugated inducing object of a representative has continuations of the forward
operator and of both operators of the dual round trip that are regular at the trivial
parameter. -/
def RegularRepresentative (A : Representatives a ha mu t) : Prop :=
  ∃ (p₀ : RationalOperatorContinuationData (Domain (BgOf A)) (Operator (BgOf A)))
    (p₁ : RationalOperatorContinuationData (Domain (BgOf A).contragredient)
      (Operator (BgOf A).contragredient))
    (p₂ : RationalOperatorContinuationData (ReverseDomain (BgOf A).contragredient)
      (ReverseOperator (BgOf A).contragredient)),
    z ∈ p₀.regularRegion ∧ z⁻¹ ∈ p₁.regularRegion ∧ z⁻¹ ∈ p₂.regularRegion

/-- The trivial unitary parameter of the conjugated Levi is the unit. -/
theorem trivialParameter_eq_one : z = 1 := by
  rw [map_one, map_one]

/-- If the conjugated inducing object of `A` is the twist of that of `A₀` by `τ`, continuations
on `A₀` regular at `τ` and at `τ⁻¹` give the regularity of `A` at the trivial parameter. -/
theorem regularRepresentative_of_twistEquiv {A₀ A : Representatives a ha mu t}
    (τ : unramifiedCharacters (normCharacters χg))
    (e : (twistObject χg τ (BgOf A₀)).representation.Equiv (BgOf A).representation)
    (p₀ : RationalOperatorContinuationData (Domain (BgOf A₀)) (Operator (BgOf A₀)))
    (p₁ : RationalOperatorContinuationData (Domain (BgOf A₀).contragredient)
      (Operator (BgOf A₀).contragredient))
    (p₂ : RationalOperatorContinuationData (ReverseDomain (BgOf A₀).contragredient)
      (ReverseOperator (BgOf A₀).contragredient))
    (h₀ : τ ∈ p₀.regularRegion) (h₁ : τ⁻¹ ∈ p₁.regularRegion) (h₂ : τ⁻¹ ∈ p₂.regularRegion) :
    RegularRepresentative C n hi A := by
  have hz : z = 1 := trivialParameter_eq_one C n
  let e' : (twistObject χg τ⁻¹ (BgOf A₀).contragredient).representation.Equiv
      (BgOf A).contragredient.representation :=
    (dualTwistEquiv χg τ (BgOf A₀)).symm.trans (smoothContragredientEquiv e.symm)
  refine ⟨DynamicCommonLeviCompact.compactContinuation_baseChange χg hG K hK
      (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa
      (P').cocharacter (P').centralizer_eq (P').iwasawa hδ τ e p₀,
    DynamicCommonLeviCompact.compactContinuation_baseChange χg hG K hK
      (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa
      (P').cocharacter (P').centralizer_eq (P').iwasawa hδ τ⁻¹ e' p₁,
    DynamicCommonLeviCompact.compactContinuation_baseChange χg hG K hK
      (P').cocharacter (P').centralizer_eq (P').iwasawa
      (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa hδ' τ⁻¹ e' p₂, ?_, ?_, ?_⟩
  · change τ * z ∈ p₀.regularRegion
    rw [hz, mul_one]
    exact h₀
  · change τ⁻¹ * z⁻¹ ∈ p₁.regularRegion
    rw [hz, inv_one, mul_one]
    exact h₁
  · change τ⁻¹ * z⁻¹ ∈ p₂.regularRegion
    rw [hz, inv_one, mul_one]
    exact h₂

/-- An equivalence of representatives gives an equivalence of their conjugated inducing
objects, with the same linear map. -/
def conjugateDynamicEquiv {A B : Representatives a ha mu t}
    (e : A.val.obj.representation.Equiv B.val.obj.representation) :
    (BgOf A).representation.Equiv (BgOf B).representation :=
  SmoothRep.equivOfIso ((SmoothRep.pullbackFunctor (leviConjugation (r).hom g).symm).mapIso
    ((conjugationFunctor 1 (WeylComparison.reverseLeviMembership r)).mapIso (SmoothRep.mkIso e)))

variable [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)

set_option hygiene false in
local notation "model" => chosenLeviModel t.1
set_option hygiene false in
local notation "eT" => (model).unitaryCoordinates.toMulEquiv
set_option hygiene false in
local notation "twistAt" x:max => discreteSeriesOrbitMap ((model).splitCenter (a t.1))
  ((model).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1) (model).normCharacters
  (discreteSeriesClass ((model).splitCenter (a t.1))
    ((model).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1) (base a ha mu t)
    (orbitRepresentative_isSquareIntegrable (model) (a t.1) (ha t.1) (mu t.1) t.2)) x
set_option hygiene false in
local notation "Ψ" => (characterRestrictEquiv (model) r).trans (unitaryConjugateEquiv (r).hom g)

omit [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))] in
/-- Every representative of the twist of the base point by `x` is regular at the trivial
parameter, provided the conjugated chart image of `x` is a regular parameter of the base
representative. -/
theorem regularRepresentative_of_twist
    (p₀ : RationalOperatorContinuationData (Domain (BgOf (baseRepresentative (model)
      (base a ha mu t)))) (Operator (BgOf (baseRepresentative (model) (base a ha mu t)))))
    (p₁ : RationalOperatorContinuationData
      (Domain (BgOf (baseRepresentative (model) (base a ha mu t))).contragredient)
      (Operator (BgOf (baseRepresentative (model) (base a ha mu t))).contragredient))
    (p₂ : RationalOperatorContinuationData
      (ReverseDomain (BgOf (baseRepresentative (model) (base a ha mu t))).contragredient)
      (ReverseOperator (BgOf (baseRepresentative (model) (base a ha mu t))).contragredient))
    (x : unitaryUnramifiedCharacters (model).normCharacters)
    (hx : unitaryParameter χg (Ψ x) ∈ p₀.regularRegion ∧
      (unitaryParameter χg (Ψ x))⁻¹ ∈ p₁.regularRegion ∧
      (unitaryParameter χg (Ψ x))⁻¹ ∈ p₂.regularRegion)
    (A : Representatives a ha mu t)
    (hA : GlobalSynthesis.componentOrbitPoint a ha mu t A = twistAt x) :
    RegularRepresentative C n hi A := by
  let π := base a ha mu t
  let Az := unitaryOrbitParameterRepresentative (model).normCharacters π eT (eT x)
  -- the literal twist and `A` have the same class
  have h1 : GlobalSynthesis.componentOrbitPoint a ha mu t Az = twistAt ((eT).symm (eT x)) :=
    Subtype.ext (Subtype.ext rfl)
  rw [MulEquiv.symm_apply_apply] at h1
  have hclass : (Quotient.mk _ Az.val : SmoothDualClass.{0, u, uV} (k := ℂ) (G := levi t.1)) =
      Quotient.mk _ A.val := congrArg (fun ω => ω.val.val) (h1.trans hA.symm)
  let eA : Az.val.obj.representation.Equiv A.val.obj.representation :=
    SmoothRep.equivOfIso ((irreducibleAdmissibleProperty (k := ℂ) (G := levi t.1)).ι.mapIso
      (Classical.choice (Quotient.exact hclass)))
  -- the conjugated twist of the base object
  let e₁ := targetTwistEquiv (model) (d t.1) hP n π r (eT x) 1
  have hone : (DynamicOppositeStandardIntertwining.parameterTransport χg
      (unitaryParameter χg zg)).val.toMonoidHom = 1 := by
    rw [map_one, map_one, map_one]
    rfl
  let e₂ := twistEquivOfEqOne (BgOf Az)
    (DynamicOppositeStandardIntertwining.parameterTransport χg (unitaryParameter χg zg)).val.toMonoidHom
    (unramifiedCharacter_isOpen_ker _ _) hone
  let e := (e₁.trans e₂).trans (conjugateDynamicEquiv C n eA)
  have hτ : unitaryConjugateParameter (r).hom g (1 * dynamicParameter (model) r (eT x)) = Ψ x := by
    rw [one_mul]
    change unitaryConjugateParameter (r).hom g
        (SourceDensity.characterRestrict (model) r ((eT).symm (eT x))) =
      unitaryConjugateParameter (r).hom g (SourceDensity.characterRestrict (model) r x)
    rw [MulEquiv.symm_apply_apply]
  obtain ⟨hx₀, hx₁, hx₂⟩ := hx
  rw [← hτ] at hx₀ hx₁ hx₂
  exact regularRepresentative_of_twistEquiv C n hi _ e p₀ p₁ p₂ hx₀ hx₁ hx₂

/-- **Regularity on almost every orbit point** (Waldspurger VI.4.1(ii), pp. 311–313). For almost
every point of the orbit, the chosen representative has continuations of the forward operator and
of both operators of the dual round trip that are regular at the trivial parameter. -/
theorem ae_regularRepresentative :
    ∀ᵐ ω ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t,
      RegularRepresentative C n hi
        (Classical.choose (GlobalSynthesis.componentOrbitPoint_surjective a ha mu t ω)) := by
  let haar := SourceMeasure.unitaryCharacterHaar (model) (a t.1) (ha t.1) (hindex t.1)
  let meas := Measure.map Ψ haar
  have : meas.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map haar Ψ
  obtain ⟨p₀, p₁, p₂, R, hR, hRae, hRreg⟩ :=
    exists_regularizedWeakOpenConullChart C n (baseRepresentative (model) (base a ha mu t)) hi meas
  have hE : IsOpen (Ψ ⁻¹' R) := hR.preimage (Ψ).continuous
  have hconull : ∀ᵐ x ∂haar, x ∈ Ψ ⁻¹' R :=
    ae_of_ae_map (Ψ).continuous.aemeasurable hRae
  refine GlobalSynthesis.ae_componentOrbit_of_unitaryOpen a ha mu hindex t hE hconull ?_
  intro x hx
  exact regularRepresentative_of_twist C n hi p₀ p₁ p₂ x (hRreg _ hx) _
    (Classical.choose_spec (GlobalSynthesis.componentOrbitPoint_surjective a ha mu t _))

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
