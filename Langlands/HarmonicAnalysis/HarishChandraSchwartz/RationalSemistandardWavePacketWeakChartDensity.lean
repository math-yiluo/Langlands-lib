import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakDualDensity
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularConull
import Langlands.Representation.Plancherel.DynamicCommonLeviPairFractionBaseChange
import Langlands.Representation.Plancherel.DynamicCommonLeviPairTransposeClearing

/-! # The orbit density in the chart of a twist of the base representative -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections InvariantComparison
open DynamicCommonLeviComposition
open DynamicOppositeStandardIntertwining (normCharacters)
open ActualCommonLeviV3 (unitaryParameter)
open ActualConjugateLeviCoherence (LeviNormalization)
open ActualConjugateLeviV3 (unitaryConjugateParameter)
open ActualCommonLeviTensor (twistObject dualTwistEquiv)
open UnramifiedOperatorFamily
open RationalPlancherelDensity

open private oppositeIndex oppositeParabolic
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

open private pairFullDomain_continuation
  from Langlands.Representation.Plancherel.ActualOppositeFullDomainContinuationProof

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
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
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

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
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d

variable {t : Theta} {q : SemistandardSpectralIndex i}
  (n : C.Lift t q) (hi : IsMaximalSplitTorus i)

set_option hygiene false in
local notation "r" => C.presentation t.1
set_option hygiene false in
local notation "r'" => C.presentation q
set_option hygiene false in
local notation "Kd" => (d t.1).compact
set_option hygiene false in
local notation "hKd" => (d t.1).isCompact
set_option hygiene false in
local notation "hP" => C.centralizer_le t.1
set_option hygiene false in
local notation "g" => (compactPoint hP Kd n : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => ((r).hom ≫ (G.innerIso g).hom)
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
local notation "Domain" => pairFullDomainRegion χg Kd hKd
  (Pbar).cocharacter (Pbar).centralizer_eq (P').cocharacter
set_option hygiene false in
local notation "ReverseDomain" => pairFullDomainRegion χg Kd hKd
  (P').cocharacter (P').centralizer_eq (Pbar).cocharacter
set_option hygiene false in
local notation "Operator" => DynamicCommonLeviCompact.compactFamily χg hG Kd hKd
  (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa
  (P').cocharacter (P').centralizer_eq (P').iwasawa hδ
set_option hygiene false in
local notation "ReverseOperator" => DynamicCommonLeviCompact.compactFamily χg hG Kd hKd
  (P').cocharacter (P').centralizer_eq (P').iwasawa
  (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa hδ'
set_option hygiene false in
local notation "Lg" => DynamicOppositeStandardIntertwining.parameterScheme χg
set_option hygiene false in
local notation "hpg" => DynamicOppositeCanonicalScalar.parameterProjection_continuous χg
set_option hygiene false in
local notation "hLg" =>
  DynamicOppositeStandardIntertwining.parameterScheme_isConnectedReductive χg hG
set_option hygiene false in
local notation "BarPicture" A:max => CompactInductionPicture
  (commonDecomposition χg (Pbar).cocharacter (Pbar).centralizer_eq) Kd (BgOf A).contragredient
set_option hygiene false in
local notation "Ug" => unitaryUnramifiedCharacters (normCharacters χg)

variable (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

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
set_option hygiene false in
local notation "A₀" => baseRepresentative (model) (base a ha mu t)

set_option maxHeartbeats 6400000 in
/-- **The orbit density in the twisting chart** (Waldspurger VI.4.1(ii), p. 313). Let `p₁`,
`p₂` be full-domain continuations of the compact integrals from the opposite parabolic to the
target and back on the smooth dual of the conjugated base representative, whose round trips
are one scalar on a nonempty open set, and let `S` be the fraction extracted from `p₂ ∘ p₁` by
a normalized coefficient, with `S⁻¹` regular at every unitary parameter. Then at the twist of
the base point by every unitary character `x`, the density is the Plancherel constant times the
value of `S⁻¹` at the inverse of the conjugated chart image of `x`. -/
theorem componentDensity_twistAt
    {L : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}
    (hν : IsGenericCocharacter i ν)
    (hsrc : SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := L))
    (p₁ : RationalOperatorContinuationData (Domain (BgOf A₀).contragredient)
      (Operator (BgOf A₀).contragredient))
    (p₂ : RationalOperatorContinuationData (ReverseDomain (BgOf A₀).contragredient)
      (ReverseOperator (BgOf A₀).contragredient))
    {D₁ D₂ E : Set (unramifiedCharacters (normCharacters χg))}
    (hD₁ : IsOpen D₁) (hne₁ : D₁.Nonempty) (hD₁Ω : D₁ ⊆ Domain (BgOf A₀).contragredient)
    (hD₂ : IsOpen D₂) (hne₂ : D₂.Nonempty) (hD₂Ω : D₂ ⊆ ReverseDomain (BgOf A₀).contragredient)
    (hE : IsOpen E) (hneE : E.Nonempty)
    (hE₁ : E ⊆ p₁.regularRegion) (hE₂ : E ⊆ p₂.regularRegion)
    (hscalar : ∀ y (hy : y ∈ E), ∃ c : ℂ,
      (p₂.continuedOperator ⟨y, hE₂ hy⟩).comp (p₁.continuedOperator ⟨y, hE₁ hy⟩) =
          c • LinearMap.id ∧
        (p₁.continuedOperator ⟨y, hE₁ hy⟩).comp (p₂.continuedOperator ⟨y, hE₂ hy⟩) =
          c • LinearMap.id)
    (v : BarPicture A₀) (ℓ : BarPicture A₀ →ₗ[ℂ] ℂ) (hℓ : ℓ v = 1)
    (hreg : RationalFunctionUnitaryRegular Lg hLg
      (continuedCompositeRationalScalar Lg hpg hLg p₁ p₂ (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω)
        v ℓ)⁻¹)
    (x : unitaryUnramifiedCharacters (model).normCharacters) :
    GlobalForm.componentDensity hG a ha mu C.presentation Q t (twistAt x) =
      (plancherelDensityConstant i (r).cocharacter (Q t).compact (Q t).isCompact : ℂ) *
        rationalUnitaryValue Lg hLg
          (continuedCompositeRationalScalar Lg hpg hLg p₁ p₂ (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω)
            v ℓ)⁻¹ hreg (Ψ x)⁻¹ := by
  let π := base a ha mu t
  let Az := unitaryOrbitParameterRepresentative (model).normCharacters π eT (eT x)
  -- the literal twist has the orbit point `twistAt x`
  have h1 : GlobalSynthesis.componentOrbitPoint a ha mu t Az = twistAt ((eT).symm (eT x)) :=
    Subtype.ext (Subtype.ext rfl)
  rw [MulEquiv.symm_apply_apply] at h1
  -- the conjugated twist of the base object, and its dual
  let e₁ := targetTwistEquiv (model) (d t.1) hP n π r (eT x) 1
  have hone : (DynamicOppositeStandardIntertwining.parameterTransport χg
      (unitaryParameter χg (unitaryConjugateParameter (r).hom g 1))).val.toMonoidHom = 1 := by
    rw [map_one, map_one, map_one]
    rfl
  let e₂ := twistEquivOfEqOne (BgOf Az)
    (DynamicOppositeStandardIntertwining.parameterTransport χg
      (unitaryParameter χg (unitaryConjugateParameter (r).hom g 1))).val.toMonoidHom
    (unramifiedCharacter_isOpen_ker _ _) hone
  let τu : Ug := unitaryConjugateParameter (r).hom g (1 * dynamicParameter (model) r (eT x))
  have hτ : τu = Ψ x := by
    change unitaryConjugateParameter (r).hom g (1 * dynamicParameter (model) r (eT x)) = Ψ x
    rw [one_mul]
    change unitaryConjugateParameter (r).hom g
        (SourceDensity.characterRestrict (model) r ((eT).symm (eT x))) =
      unitaryConjugateParameter (r).hom g (SourceDensity.characterRestrict (model) r x)
    rw [MulEquiv.symm_apply_apply]
  let τ := unitaryParameter χg τu
  let e : (twistObject χg τ (BgOf A₀)).representation.Equiv (BgOf Az).representation :=
    e₁.trans e₂
  let e' : (twistObject χg τ⁻¹ (BgOf A₀).contragredient).representation.Equiv
      (BgOf Az).contragredient.representation :=
    (dualTwistEquiv χg τ (BgOf A₀)).symm.trans (smoothContragredientEquiv e.symm)
  -- transported continuations and normalized coefficient on the twist
  let p₁' := DynamicCommonLeviCompact.compactContinuation_baseChange χg hG Kd hKd
    (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa
    (P').cocharacter (P').centralizer_eq (P').iwasawa hδ τ⁻¹ e' p₁
  let p₂' := DynamicCommonLeviCompact.compactContinuation_baseChange χg hG Kd hKd
    (P').cocharacter (P').centralizer_eq (P').iwasawa
    (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa hδ' τ⁻¹ e' p₂
  let E₀ := DynamicCommonLeviCompact.compactBaseChange χg Kd hKd (Pbar).cocharacter
    (Pbar).centralizer_eq τ⁻¹ e'
  let w := E₀ v
  let m : BarPicture Az →ₗ[ℂ] ℂ := ℓ.comp E₀.symm.toLinearMap
  have hm : m w = 1 := by
    change ℓ (E₀.symm (E₀ v)) = 1
    rw [LinearEquiv.symm_apply_apply]
    exact hℓ
  let tr := unramifiedParameterTranslation (normCharacters χg) τ⁻¹
  have hpre {D : Set (unramifiedCharacters (normCharacters χg))} (hne : D.Nonempty) :
      (tr ⁻¹' D).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨tr.symm y, by simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply]⟩
  have hΩ' : (Domain (BgOf Az).contragredient).Nonempty :=
    (hpre hne₁).mono fun y hy =>
      (DynamicCommonLeviCompact.pairFullDomainRegion_baseChange_iff χg Kd hKd
        (Pbar).cocharacter (Pbar).centralizer_eq (P').cocharacter τ⁻¹ e' y).mp (hD₁Ω hy)
  have hΛ' : (ReverseDomain (BgOf Az).contragredient).Nonempty :=
    (hpre hne₂).mono fun y hy =>
      (DynamicCommonLeviCompact.pairFullDomainRegion_baseChange_iff χg Kd hKd
        (P').cocharacter (P').centralizer_eq (Pbar).cocharacter τ⁻¹ e' y).mp (hD₂Ω hy)
  -- the fraction on the twist is the translate of the base fraction
  have hscalar' : ∀ y : ↥(p₁.regularRegion ∩ p₂.regularRegion), y.val ∈ E →
      ∃ c : ℂ, p₁.continuedComposite p₂ y = c • LinearMap.id := by
    intro y hy
    have h := hscalar y.val hy
    exact ⟨h.choose, h.choose_spec.1⟩
  have hS := DynamicCommonLeviCompact.continuedCompositeRationalScalar_pair_baseChange χg hG Kd
    hKd (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa
    (P').cocharacter (P').centralizer_eq (P').iwasawa hδ hδ' (BgOf A₀).contragredient
    (BgOf Az).contragredient τ⁻¹ e' p₁ p₂ hD₁ hne₁ hD₁Ω hD₂ hne₂ hD₂Ω hE hneE hscalar'
    p₁' p₂' hΩ' hΛ' v ℓ hℓ w m hm
  -- the density at the twist
  have hdensex := componentDensity_eq_dualRoundTrip C n Az hi Q hν hsrc p₁' p₂' hΩ' hΛ' w m hm
  have hdens := hdensex.2.choose_spec
  rw [← h1, hdens]
  congr 1
  -- values: the translate by the unitary `τu⁻¹`
  have hval : rationalUnitaryValue Lg hLg _ (hreg.translation Lg hLg τu⁻¹) 1 =
      rationalUnitaryValue Lg hLg _ hreg τu⁻¹ :=
    (rationalUnitaryValue_translation Lg hLg hreg τu⁻¹ 1).trans (by rw [mul_one])
  have hfg : (continuedCompositeRationalScalar Lg hpg hLg p₁' p₂' hΩ' hΛ' w m)⁻¹ =
      rationalUnramifiedFunctionFieldTranslation Lg hpg hLg (unitaryToUnramified Lg τu⁻¹)
        (continuedCompositeRationalScalar Lg hpg hLg p₁ p₂ (hne₁.mono hD₁Ω)
          (hne₂.mono hD₂Ω) v ℓ)⁻¹ := by
    rw [hS, map_inv₀]
    rfl
  rw [← hτ]
  exact (congrFun (rationalUnitaryValue_congr Lg hLg hfg _ (hreg.translation Lg hLg τu⁻¹))
    1).trans hval

set_option hygiene false in
local notation "TargetPicture" A:max => CompactInductionPicture
  (commonDecomposition χg (P').cocharacter (P').centralizer_eq) Kd (BgOf A).contragredient
set_option hygiene false in
local notation "BarPictureB" A:max => CompactInductionPicture
  (commonDecomposition χg (Pbar).cocharacter (Pbar).centralizer_eq) Kd (BgOf A)
set_option hygiene false in
local notation "TargetPictureB" A:max => CompactInductionPicture
  (commonDecomposition χg (P').cocharacter (P').centralizer_eq) Kd (BgOf A)
set_option hygiene false in
local notation "Rg" => unramifiedRegularFunctions (normCharacters χg)
set_option hygiene false in
local notation "Xg" => unramifiedCharacters (normCharacters χg)

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))] in
set_option maxHeartbeats 6400000 in
/-- A full-domain continuation of the compact integral from the opposite parabolic to the target
on the conjugated representative, with a nonempty open subset of its convergence domain. -/
theorem exists_forwardContinuation (A : Representatives a ha mu t) :
    ∃ (_ : RationalOperatorContinuationData (Domain (BgOf A)) (Operator (BgOf A)))
      (D₀ : Set Xg), IsOpen D₀ ∧ D₀.Nonempty ∧ D₀ ⊆ Domain (BgOf A) := by
  have hN := exists_normalizedOppositeToTarget C n A
  have hU := hN.choose_spec.choose_spec.1
  have hj := (conjugateNormalization (representativeNormalization (model) r (base a ha mu t)
    (C.normalization t) A) g).splitCenter.choose_spec.choose_spec.1
  let D := conjugateNormalization (representativeNormalization (model) r (base a ha mu t)
    (C.normalization t) A) g
  exact ⟨(pairFullDomain_continuation χg hG Kd hKd (Pbar).cocharacter (Pbar).centralizer_eq
      (Pbar).iwasawa (P').cocharacter (P').centralizer_eq (P').iwasawa (BgOf A) hj
      D.squareIntegrable.1 D.irreducible hU.choose).some, hU.choose.region, hU.choose.isOpen_region, hU.choose.nonempty_region,
    hU.choose.converges⟩

set_option maxHeartbeats 3200000 in
/-- A density bound on the orbit gives a bound by the values of every extracted dual round-trip
fraction: if `|Q((Ψ x)⁻¹)|² ≤ C |µ(twistAt x)|` for every unitary `x`, then
`|Q(y)|² ≤ C |c_P| |S⁻¹(y)|` at every unitary parameter `y`. -/
theorem sq_le_unitaryValue_of_density
    {L : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}
    (hν : IsGenericCocharacter i ν)
    (hsrc : SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := L))
    (p₁ : RationalOperatorContinuationData (Domain (BgOf A₀).contragredient)
      (Operator (BgOf A₀).contragredient))
    (p₂ : RationalOperatorContinuationData (ReverseDomain (BgOf A₀).contragredient)
      (ReverseOperator (BgOf A₀).contragredient))
    {D₁ D₂ E : Set (unramifiedCharacters (normCharacters χg))}
    (hD₁ : IsOpen D₁) (hne₁ : D₁.Nonempty) (hD₁Ω : D₁ ⊆ Domain (BgOf A₀).contragredient)
    (hD₂ : IsOpen D₂) (hne₂ : D₂.Nonempty) (hD₂Ω : D₂ ⊆ ReverseDomain (BgOf A₀).contragredient)
    (hE : IsOpen E) (hneE : E.Nonempty)
    (hE₁ : E ⊆ p₁.regularRegion) (hE₂ : E ⊆ p₂.regularRegion)
    (hscalar : ∀ y (hy : y ∈ E), ∃ c : ℂ,
      (p₂.continuedOperator ⟨y, hE₂ hy⟩).comp (p₁.continuedOperator ⟨y, hE₁ hy⟩) =
          c • LinearMap.id ∧
        (p₁.continuedOperator ⟨y, hE₁ hy⟩).comp (p₂.continuedOperator ⟨y, hE₂ hy⟩) =
          c • LinearMap.id)
    (Qr : Rg) (Cr : ℝ)
    (hbound : ∀ x : unitaryUnramifiedCharacters (model).normCharacters,
      ‖Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹)‖ ^ 2 ≤
        Cr * ‖GlobalForm.componentDensity hG a ha mu C.presentation Q t (twistAt x)‖)
    (v : BarPicture A₀) (ℓ : BarPicture A₀ →ₗ[ℂ] ℂ) (hℓ : ℓ v = 1)
    (hreg : RationalFunctionUnitaryRegular Lg hLg
      (continuedCompositeRationalScalar Lg hpg hLg p₁ p₂ (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω)
        v ℓ)⁻¹) (y : Ug) :
    ‖Qr.val (unitaryToUnramified Lg y)‖ ^ 2 ≤
      (Cr * |plancherelDensityConstant i (r).cocharacter (Q t).compact (Q t).isCompact|) *
        ‖rationalUnitaryValue Lg hLg _ hreg y‖ := by
  let x := (Ψ).symm y⁻¹
  have hx : (Ψ x)⁻¹ = y := by
    simp only [x, ContinuousMulEquiv.apply_symm_apply, inv_inv]
  have hdens := componentDensity_twistAt C n hi Q hν hsrc p₁ p₂ hD₁ hne₁ hD₁Ω hD₂ hne₂ hD₂Ω
    hE hneE hE₁ hE₂ hscalar v ℓ hℓ hreg x
  have e1 : ‖GlobalForm.componentDensity hG a ha mu C.presentation Q t (twistAt x)‖ =
      |plancherelDensityConstant i (r).cocharacter (Q t).compact (Q t).isCompact| *
        ‖rationalUnitaryValue Lg hLg _ hreg y‖ := by
    rw [hdens, norm_mul, Complex.norm_real, Real.norm_eq_abs, hx]
  have e2 : ‖Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹)‖ = ‖Qr.val (unitaryToUnramified Lg y)‖ :=
    congrArg (fun w => ‖Qr.val (unitaryToUnramified Lg w)‖) hx
  have hb := hbound x
  rw [e2, e1] at hb
  calc ‖Qr.val (unitaryToUnramified Lg y)‖ ^ 2 ≤ _ := hb
    _ = _ := by ring

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))] in
set_option maxHeartbeats 3200000 in
/-- **Clearing the forward integral on the representative.** Let `p₂` continue the integral
from the target back to the opposite parabolic on the smooth dual of the conjugated base
representative, with `c · num(p₂) = den(p₂) · N₂`. Then a full-domain continuation `p₀` of the
forward integral on the representative, with an open subset of its domain, satisfies
`c(z⁻¹) · num(p₀)(z) = den(p₀)(z) · N₀(z)` for a polynomial `N₀`. -/
theorem exists_forwardTransposeClearing
    {L : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}
    (hν : IsGenericCocharacter i ν)
    (hsrc : SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := L))
    (p₂ : RationalOperatorContinuationData (ReverseDomain (BgOf A₀).contragredient)
      (ReverseOperator (BgOf A₀).contragredient))
    (c : Rg) (N₂ : Xg → TargetPicture A₀ →ₗ[ℂ] BarPicture A₀)
    (hN₂ : IsPolynomialOperatorOn Set.univ (fun w => N₂ w.val))
    (hcl₂ : ∀ z, c.val z • p₂.numerator z = p₂.denominator.val z • N₂ z) :
    ∃ (p₀ : RationalOperatorContinuationData (Domain (BgOf A₀)) (Operator (BgOf A₀)))
      (D₀ : Set Xg) (_ : IsOpen D₀) (_ : D₀.Nonempty) (_ : D₀ ⊆ Domain (BgOf A₀))
      (N₀ : Xg → BarPictureB A₀ →ₗ[ℂ] TargetPictureB A₀),
      IsPolynomialOperatorOn Set.univ (fun w => N₀ w.val) ∧
      ∀ z, (unramifiedRegularInversion (normCharacters χg) c).val z • p₀.numerator z =
        p₀.denominator.val z • N₀ z := by
  let A := A₀
  have hfw := exists_forwardContinuation C n hi A
  let p₀ := hfw.choose
  have hf₁ := hfw.choose_spec
  let D₀ := hf₁.choose
  have hf₂ := hf₁.choose_spec
  let hcof := compactOpenCofinal_of_nonarchimedean (DynamicOppositeStandardIntertwining.levi χg)
  have : SecondCountableTopology (DynamicOppositeStandardIntertwining.levi χg) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let Dg := conjugateNormalization (representativeNormalization (model) r (base a ha mu t)
    (C.normalization t) A) g
  have hadmBg : (BgOf A).IsAdmissible := Dg.squareIntegrable.1
  let : MeasurableSpace (DynamicOppositeStandardIntertwining.levi χg ⧸
    Subgroup.center (DynamicOppositeStandardIntertwining.levi χg)) := borel _
  have : BorelSpace (DynamicOppositeStandardIntertwining.levi χg ⧸
    Subgroup.center (DynamicOppositeStandardIntertwining.levi χg)) := ⟨rfl⟩
  let b : InvariantPositiveForm (BgOf A).representation :=
    squareIntegrableCentralSubgroupForm Dg.center Dg.central hcof
      (DynamicOppositeHermitianAdjunctionProof.levi_modularCharacter_eq_one χg hG)
      Dg.irreducible Dg.quotientMeasure Dg.squareIntegrable
  have hspecial : BruhatTits.SpecialCompact.SpecialCompactProperties F i ν
      (Kd : Subgroup (rationalPoints G)) := by
    rw [hsrc.2.1 t.1]
    exact hsrc.1
  have hKsplit := fun p hp => commonDecomposition_projection_mem_of_specialCompact hG hi hν
    hspecial χg (C.presentation (oppositeIndex r')).cocharacter (Pbar).centralizer_eq p hp
  have hK'split := fun p hp => commonDecomposition_projection_mem_of_specialCompact hG hi hν
    hspecial χg (r').cocharacter (P').centralizer_eq p hp
  have hbot : DynamicOppositeStandardIntertwining.radical (Pbar).cocharacter ⊓
      DynamicOppositeStandardIntertwining.radical (P').cocharacter = ⊥ := by
    have h := DynamicOppositeStandardIntertwining.radical_inf_oppositeRadical (P').cocharacter
    rw [inf_comm, ← (oppositeIndex_pointSubgroups C n).2] at h
    exact h
  have hrec := fun m => (mul_comm _ _).trans
    (DynamicCommonLeviPairDual.pairHaarReciprocity χg (Q t).reflection (Q t).centralCharacters hG
      (P').cocharacter (P').centralizer_eq (Pbar).cocharacter (Pbar).centralizer_eq
      (oppositeIndex_pointSubgroups C n).2 m)
  have htr := DynamicCommonLeviPairTransposeClearing.exists_transposeClearing χg hG Kd hKd
    (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa (P').cocharacter (P').centralizer_eq
    (P').iwasawa hbot hrec hδ hδ' hKsplit hK'split (BgOf A) hadmBg b p₀ p₂ hf₂.1 hf₂.2.1
    hf₂.2.2 c N₂ hN₂ hcl₂
  exact ⟨p₀, D₀, hf₂.1, hf₂.2.1, hf₂.2.2, htr.choose, htr.choose_spec.1, htr.choose_spec.2⟩

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
