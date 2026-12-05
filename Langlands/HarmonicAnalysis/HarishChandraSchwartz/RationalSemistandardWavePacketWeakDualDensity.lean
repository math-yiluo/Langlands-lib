import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRoundTripScalar
import Langlands.Representation.Plancherel.ActualCommonLeviDualScalarRegion
import Langlands.Representation.Plancherel.DynamicCommonLeviPairPoleData
import Langlands.Representation.Plancherel.DynamicCommonLeviPairRoundTripFraction

/-! # The orbit density through the dual round-trip fraction -/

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
open UnramifiedOperatorFamily
open RationalPlancherelDensity

open private pairFullDomain_continuation
  from Langlands.Representation.Plancherel.ActualOppositeFullDomainContinuationProof

open private oppositeIndex oppositeParabolic regularizedWeakIntertwiningFiber
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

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
  (n : C.Lift t q) (A : Representatives a ha mu t) (hi : IsMaximalSplitTorus i)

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
local notation "zg" => unitaryConjugateParameter (r).hom g 1
set_option hygiene false in
local notation "z" => unitaryParameter χg zg
set_option hygiene false in
local notation "Bg" => conjugateRepresentation (r).hom g (WeylComparison.dynamicInducing r A.val.obj)
set_option hygiene false in
local notation "Dg" => conjugateNormalization
  (representativeNormalization (chosenLeviModel t.1) r (base a ha mu t) (C.normalization t) A) g
set_option hygiene false in
local notation "Pbar" => oppositeParabolic C n
set_option hygiene false in
local notation "P'" => WeylComparison.targetParabolic r r' (d t.1) (d q) hP n (C.sameCompact t.1 q)

set_option hygiene false in
local notation "Bζ" => changeRepresentation χg (r').hom (P').centralizer_eq Bg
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
local notation "h₀" => commonDecomposition χg (P').cocharacter (P').centralizer_eq
set_option hygiene false in
local notation "DualPicture" => CompactInductionPicture (h₀) Kd (Bg).contragredient
set_option hygiene false in
local notation "Lζ" => DynamicOppositeStandardIntertwining.parameterScheme (r').hom
set_option hygiene false in
local notation "hLζ" => DynamicOppositeStandardIntertwining.parameterScheme_isConnectedReductive
  (r').hom hG

variable (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

set_option hygiene false in
local notation "Lg" => DynamicOppositeStandardIntertwining.parameterScheme χg
set_option hygiene false in
local notation "hpg" => DynamicOppositeCanonicalScalar.parameterProjection_continuous χg
set_option hygiene false in
local notation "hLg" =>
  DynamicOppositeStandardIntertwining.parameterScheme_isConnectedReductive χg hG
set_option hygiene false in
local notation "BarPicture" => CompactInductionPicture
  (commonDecomposition χg (Pbar).cocharacter (Pbar).centralizer_eq) Kd (Bg).contragredient

/-- **The orbit density through the dual round trip** (Waldspurger VI.4.1(ii), p. 313). At a
special compact common to all the data, for any full-domain continuations `p₁`, `p₂` of the
compact integrals from the opposite parabolic to the target and back on the smooth dual of the
conjugated representative, the fraction `S` extracted from `p₂ ∘ p₁` is nonzero, `S⁻¹` is
regular at every unitary parameter, and the density at the class of the representative is the
Plancherel constant times the value of `S⁻¹` at the trivial parameter. -/
theorem componentDensity_eq_dualRoundTrip
    {L : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}
    (hν : IsGenericCocharacter i ν)
    (hsrc : SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := L))
    (p₁ : RationalOperatorContinuationData (Domain (Bg).contragredient)
      (Operator (Bg).contragredient))
    (p₂ : RationalOperatorContinuationData (ReverseDomain (Bg).contragredient)
      (ReverseOperator (Bg).contragredient))
    (hΩ₁ : (Domain (Bg).contragredient).Nonempty)
    (hΩ₂ : (ReverseDomain (Bg).contragredient).Nonempty)
    (v : BarPicture) (ℓ : BarPicture →ₗ[ℂ] ℂ) (hℓ : ℓ v = 1) :
    continuedCompositeRationalScalar Lg hpg hLg p₁ p₂ hΩ₁ hΩ₂ v ℓ ≠ 0 ∧
      ∃ hreg : RationalFunctionUnitaryRegular Lg hLg
          (continuedCompositeRationalScalar Lg hpg hLg p₁ p₂ hΩ₁ hΩ₂ v ℓ)⁻¹,
        GlobalForm.componentDensity hG a ha mu C.presentation Q t
            (GlobalSynthesis.componentOrbitPoint a ha mu t A) =
          (plancherelDensityConstant i (r).cocharacter (Q t).compact (Q t).isCompact : ℂ) *
            rationalUnitaryValue Lg hLg
              (continuedCompositeRationalScalar Lg hpg hLg p₁ p₂ hΩ₁ hΩ₂ v ℓ)⁻¹ hreg 1 := by
  have hPK' : ∀ x : rationalPoints G,
      ∃ p : DynamicOppositeStandardIntertwining.parabolic (r').hom,
      ∃ k : Kd, x = (p : rationalPoints G) * (k : rationalPoints G) := (P').iwasawa
  have hOppK' : ∀ x : rationalPoints G,
      ∃ p : DynamicOppositeStandardIntertwining.oppositeParabolic (r').hom,
      ∃ k : Kd, x = (p : rationalPoints G) * (k : rationalPoints G) := by
    intro x
    obtain ⟨p, k, hx⟩ := (Pbar).iwasawa x
    have hp : (p : rationalPoints G) ∈
        DynamicOppositeStandardIntertwining.oppositeParabolic (P').cocharacter :=
      Eq.mp (congrArg (fun H => (p : rationalPoints G) ∈ H) (oppositeIndex_pointSubgroups C n).1)
        p.property
    exact ⟨⟨p, hp⟩, k, hx⟩
  obtain ⟨Ps⟩ := OppositeScalarData.nonempty_pullback (Q t).reflection (Q t).centralCharacters
    hKd hPK' hOppK' (leviChange χg (r').hom (P').centralizer_eq).symm Bg (Dg).irreducible
    (Dg).center (Dg).central (Dg).quotientMeasure (Dg).squareIntegrable
  obtain ⟨hregζ, hdens⟩ := componentDensity_eq_targetScalar C n A Q hν hi hsrc hPK' hOppK' Ps
  -- the scalar inverse data of the normalized comparison and an open generic set
  obtain ⟨_, _, hU, _⟩ := exists_normalizedOppositeToTarget C n A
  obtain ⟨p, pDual, ⟨s⟩, ⟨-, -, -, O, hO, hOne, hOD, -, -⟩, -⟩ := hU
  obtain ⟨E, hE, hneE, hE₁, hE₂, hscalar⟩ :=
    ActualCommonLeviDualScalarRegion.exists_dualScalarRegion χg hG Kd hKd
      (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa
      (P').cocharacter (P').centralizer_eq (P').iwasawa Bg p pDual s hO hOne hOD p₁ p₂ hΩ₁ hΩ₂
  -- the canonical scalar as the inverted dual round-trip fraction
  have hspecial : BruhatTits.SpecialCompact.SpecialCompactProperties F i ν
      (Kd : Subgroup (rationalPoints G)) := by
    rw [hsrc.2.1 t.1]
    exact hsrc.1
  have hKsplit := fun p hp => commonDecomposition_projection_mem_of_specialCompact hG hi hν
    hspecial χg (r').cocharacter (P').centralizer_eq p hp
  have hK'split := fun p hp => commonDecomposition_projection_mem_of_specialCompact hG hi hν
    hspecial χg (C.presentation (oppositeIndex r')).cocharacter (Pbar).centralizer_eq p hp
  obtain ⟨u, ℓ', hℓ', hne, hPs⟩ :=
    DynamicCommonLeviPairRoundTripFraction.exists_scalar_eq_transport_inversion χg (r').hom
      (Pbar).cocharacter (Q t).reflection (Q t).centralCharacters hG (P').centralizer_eq
      (Pbar).centralizer_eq (oppositeIndex_pointSubgroups C n).1
      (oppositeIndex_pointSubgroups C n).2 Kd hKd hPK' hOppK' (Pbar).iwasawa hδ' hδ hKsplit
      hK'split Bg Dg Ps p₁ p₂ hΩ₁ hΩ₂
  have hswap := DynamicCommonLeviPairPoleData.continuedCompositeRationalScalar_swap χg hG Kd hKd
    (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa (P').cocharacter (P').centralizer_eq
    (P').iwasawa hδ hδ' (Bg).contragredient p₁ p₂ hΩ₁ hΩ₂ hE hneE hE₁ hE₂ hscalar v ℓ hℓ u ℓ' hℓ'
  have hPs' := hPs.trans (congrArg _ (congrArg _ hswap))
  clear hPs hswap
  obtain ⟨hS0, hreg, hval⟩ := inv_unitaryRegular_of_transport_inversion hLg hLζ
    (parameterChangeIso χg (r').hom (P').centralizer_eq) _ Ps.scalar hPs' hne hregζ
  exact ⟨hS0, hreg, hdens.trans (congrArg (fun c : ℂ => _ * c) hval)⟩

set_option hygiene false in
local notation "TargetPicture" => CompactInductionPicture
  (commonDecomposition χg (P').cocharacter (P').centralizer_eq) Kd (Bg).contragredient
set_option hygiene false in
local notation "Ug" => unitaryUnramifiedCharacters (normCharacters χg)
set_option hygiene false in
local notation "ιg" => algebraMap (unramifiedRegularFunctions (normCharacters χg))
  (rationalUnramifiedFunctionField Lg hpg hLg)

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))] in
set_option maxHeartbeats 6400000 in
/-- Full-domain continuations of the two compact integrals on the smooth dual of a
representative, with open subsets of their convergence domains and a nonempty open set of
common regular parameters on which both round trips are the same scalar. -/
theorem exists_dualScalarContinuations :
    ∃ (p₁ : RationalOperatorContinuationData (Domain (Bg).contragredient)
        (Operator (Bg).contragredient))
      (p₂ : RationalOperatorContinuationData (ReverseDomain (Bg).contragredient)
        (ReverseOperator (Bg).contragredient))
      (D₁ D₂ E : Set (unramifiedCharacters (normCharacters χg))),
      IsOpen D₁ ∧ D₁.Nonempty ∧ D₁ ⊆ Domain (Bg).contragredient ∧
      IsOpen D₂ ∧ D₂.Nonempty ∧ D₂ ⊆ ReverseDomain (Bg).contragredient ∧
      IsOpen E ∧ E.Nonempty ∧ ∃ (hE₁ : E ⊆ p₁.regularRegion) (hE₂ : E ⊆ p₂.regularRegion),
        ∀ y (hy : y ∈ E), ∃ c : ℂ,
          (p₂.continuedOperator ⟨y, hE₂ hy⟩).comp (p₁.continuedOperator ⟨y, hE₁ hy⟩) =
              c • LinearMap.id ∧
            (p₁.continuedOperator ⟨y, hE₁ hy⟩).comp (p₂.continuedOperator ⟨y, hE₂ hy⟩) =
              c • LinearMap.id := by
  -- extract the data without case analysis on the goal
  have hN := exists_normalizedOppositeToTarget C n A
  have hU := hN.choose_spec.choose_spec.1
  have hrest := hU.choose_spec.choose_spec
  let s := hrest.1.some
  have hOex := hrest.2.1.2.2.2
  have hj := (Dg).splitCenter.choose_spec.choose_spec.1
  let hcof := compactOpenCofinal_of_nonarchimedean (DynamicOppositeStandardIntertwining.levi χg)
  have hadm : (Bg).contragredient.IsAdmissible :=
    (SmoothRep.isAdmissible_contragredient_iff hcof Bg).mpr (Dg).squareIntegrable.1
  have hirr : (Bg).contragredient.IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff hcof Bg (Dg).squareIntegrable.1).mpr
      (Dg).irreducible
  let p₁ : RationalOperatorContinuationData (Domain (Bg).contragredient)
      (Operator (Bg).contragredient) :=
    (pairFullDomain_continuation χg hG Kd hKd (Pbar).cocharacter (Pbar).centralizer_eq
      (Pbar).iwasawa (P').cocharacter (P').centralizer_eq (P').iwasawa (Bg).contragredient hj
      hadm hirr s.forwardDual).some
  let p₂ : RationalOperatorContinuationData (ReverseDomain (Bg).contragredient)
      (ReverseOperator (Bg).contragredient) :=
    (pairFullDomain_continuation χg hG Kd hKd (P').cocharacter (P').centralizer_eq
      (P').iwasawa (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa (Bg).contragredient hj
      hadm hirr hU.choose_spec.choose).some
  have hEx := ActualCommonLeviDualScalarRegion.exists_dualScalarRegion χg hG Kd hKd
      (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa
      (P').cocharacter (P').centralizer_eq (P').iwasawa Bg hU.choose hU.choose_spec.choose s
      hOex.choose_spec.1 hOex.choose_spec.2.1 hOex.choose_spec.2.2.1 p₁ p₂
      (s.forwardDual.nonempty_region.mono s.forwardDual.converges)
      (hU.choose_spec.choose.nonempty_region.mono hU.choose_spec.choose.converges)
  have hE := hEx.choose_spec
  exact ⟨p₁, p₂, s.forwardDual.region, hU.choose_spec.choose.region, hEx.choose,
    s.forwardDual.isOpen_region, s.forwardDual.nonempty_region, s.forwardDual.converges,
    hU.choose_spec.choose.isOpen_region, hU.choose_spec.choose.nonempty_region,
    hU.choose_spec.choose.converges, hE.1, hE.2.1, hE.2.2.choose, hE.2.2.choose_spec.choose,
    hE.2.2.choose_spec.choose_spec⟩

set_option maxHeartbeats 6400000 in
/-- **Pole data on the smooth dual of a representative** (Waldspurger VI.4.1(ii), p. 312). Let
`p₁`, `p₂` be full-domain continuations of the compact integrals from the opposite parabolic to
the target and back on the smooth dual of the conjugated representative, with nonempty open
subsets of their convergence domains and a nonempty open set of common regular parameters where
both round trips are the same scalar. Then there are a normalized compact coefficient `(v, ℓ)`,
unitary pole presentations of `p₁` and `p₂`, one product `Q` of unitary basis-coordinate roots
clearing both, and a presentation `n / d` of the inverse of the fraction `S` extracted from
`p₂ ∘ p₁` by `(v, ℓ)`, with `d` free of unitary zeros, `Q² ∣ n` and `|Q|² |d| ≤ c |n|` at every
unitary parameter. Moreover `S⁻¹` is regular at every unitary parameter and the density at the
class of the representative is `c_P · S⁻¹(1)`. -/
theorem exists_dualPoleData
    {L : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}
    (hν : IsGenericCocharacter i ν)
    (hsrc : SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := L))
    (p₁ : RationalOperatorContinuationData (Domain (Bg).contragredient)
      (Operator (Bg).contragredient))
    (p₂ : RationalOperatorContinuationData (ReverseDomain (Bg).contragredient)
      (ReverseOperator (Bg).contragredient))
    {D₁ D₂ E : Set (unramifiedCharacters (normCharacters χg))}
    (hD₁ : IsOpen D₁) (hne₁ : D₁.Nonempty) (hD₁Ω : D₁ ⊆ Domain (Bg).contragredient)
    (hD₂ : IsOpen D₂) (hne₂ : D₂.Nonempty) (hD₂Ω : D₂ ⊆ ReverseDomain (Bg).contragredient)
    (hE : IsOpen E) (hneE : E.Nonempty)
    (hE₁ : E ⊆ p₁.regularRegion) (hE₂ : E ⊆ p₂.regularRegion)
    (hscalar : ∀ y (hy : y ∈ E), ∃ c : ℂ,
      (p₂.continuedOperator ⟨y, hE₂ hy⟩).comp (p₁.continuedOperator ⟨y, hE₁ hy⟩) =
          c • LinearMap.id ∧
        (p₁.continuedOperator ⟨y, hE₁ hy⟩).comp (p₂.continuedOperator ⟨y, hE₂ hy⟩) =
          c • LinearMap.id) :
    ∃ (v : BarPicture) (ℓ : BarPicture →ₗ[ℂ] ℂ) (_ : ℓ v = 1)
      (pres₁ : RationalOperatorPolePresentation Lg p₁.denominator p₁.numerator)
      (pres₂ : RationalOperatorPolePresentation Lg p₂.denominator p₂.numerator)
      (qs : List (RationalUnitaryBasisPole Lg))
      (N₁ : unramifiedCharacters (normCharacters χg) → BarPicture →ₗ[ℂ] TargetPicture)
      (N₂ : unramifiedCharacters (normCharacters χg) → TargetPicture →ₗ[ℂ] BarPicture)
      (nn dd : unramifiedRegularFunctions (normCharacters χg))
      (hreg : RationalFunctionUnitaryRegular Lg hLg
        (continuedCompositeRationalScalar Lg hpg hLg p₁ p₂ (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω)
          v ℓ)⁻¹),
      (∀ y : Ug, dd.val (unitaryToUnramified Lg y) ≠ 0) ∧
      ιg nn / ιg dd = (continuedCompositeRationalScalar Lg hpg hLg p₁ p₂ (hne₁.mono hD₁Ω)
        (hne₂.mono hD₂Ω) v ℓ)⁻¹ ∧
      IsPolynomialOperatorOn Set.univ (fun w => N₁ w.val) ∧
      IsPolynomialOperatorOn Set.univ (fun w => N₂ w.val) ∧
      (∀ w, pres₁.factors.remainder.val w • (rationalUnitaryPoleProduct Lg qs).val w •
        pres₁.numerator w = pres₁.denominator.val w • N₁ w) ∧
      (∀ w, pres₂.factors.remainder.val w • (rationalUnitaryPoleProduct Lg qs).val w •
        pres₂.numerator w = pres₂.denominator.val w • N₂ w) ∧
      rationalUnitaryPoleProduct Lg qs ^ 2 ∣ nn ∧
      (∃ c : ℝ, 0 ≤ c ∧ ∀ y : Ug,
        ‖(rationalUnitaryPoleProduct Lg qs).val (unitaryToUnramified Lg y)‖ ^ 2 *
            ‖dd.val (unitaryToUnramified Lg y)‖ ≤ c * ‖nn.val (unitaryToUnramified Lg y)‖) ∧
      GlobalForm.componentDensity hG a ha mu C.presentation Q t
          (GlobalSynthesis.componentOrbitPoint a ha mu t A) =
        (plancherelDensityConstant i (r).cocharacter (Q t).compact (Q t).isCompact : ℂ) *
          rationalUnitaryValue Lg hLg
            (continuedCompositeRationalScalar Lg hpg hLg p₁ p₂ (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω)
              v ℓ)⁻¹ hreg 1 := by
  let hcof := compactOpenCofinal_of_nonarchimedean (DynamicOppositeStandardIntertwining.levi χg)
  have : SecondCountableTopology (DynamicOppositeStandardIntertwining.levi χg) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hadmBg : (Bg).IsAdmissible := (Dg).squareIntegrable.1
  have hadm : (Bg).contragredient.IsAdmissible :=
    (SmoothRep.isAdmissible_contragredient_iff hcof Bg).mpr hadmBg
  have hirr : (Bg).contragredient.IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff hcof Bg hadmBg).mpr (Dg).irreducible
  -- the invariant form on the smooth dual
  let : MeasurableSpace (DynamicOppositeStandardIntertwining.levi χg ⧸
    Subgroup.center (DynamicOppositeStandardIntertwining.levi χg)) := borel _
  have : BorelSpace (DynamicOppositeStandardIntertwining.levi χg ⧸
    Subgroup.center (DynamicOppositeStandardIntertwining.levi χg)) := ⟨rfl⟩
  let b : InvariantPositiveForm (Bg).representation :=
    squareIntegrableCentralSubgroupForm (Dg).center (Dg).central hcof
      (DynamicOppositeHermitianAdjunctionProof.levi_modularCharacter_eq_one χg hG)
      (Dg).irreducible (Dg).quotientMeasure (Dg).squareIntegrable
  let bY : InvariantPositiveForm (Bg).contragredient.representation :=
    HarishChandraSchwartz.dualInvariantForm b hcof hadmBg
  -- normalized coefficients on the two compact pictures of the smooth dual
  have hx : ∃ x : Bg, x ≠ 0 := by
    have := (Dg).irreducible
    by_contra hn
    push Not at hn
    apply IsSimpleOrder.bot_ne_top (α := Subrepresentation (Bg).representation)
    apply le_antisymm bot_le
    intro w _
    change w = 0
    exact hn w
  let x := hx.choose
  have hx' : x ≠ 0 := hx.choose_spec
  have hφex := exists_compactPictureDualPairing_ne_zero
    (commonDecomposition χg (Pbar).cocharacter (Pbar).centralizer_eq) Kd hKd
    (DynamicOppositeStandardIntertwining.radical_isClosed _)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed _)
    (DynamicCommonLeviCompact.commonProjection_continuous χg (Pbar).cocharacter
      (Pbar).centralizer_eq) (Pbar).iwasawa Bg x hx'
  let φ := hφex.choose
  let φ' := hφex.choose_spec.choose
  have hφ := hφex.choose_spec.choose_spec
  have hθex := exists_compactPictureDualPairing_ne_zero
    (commonDecomposition χg (P').cocharacter (P').centralizer_eq) Kd hKd
    (DynamicOppositeStandardIntertwining.radical_isClosed _)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed _)
    (DynamicCommonLeviCompact.commonProjection_continuous χg (P').cocharacter
      (P').centralizer_eq) (P').iwasawa Bg x hx'
  let θ := hθex.choose
  let θ' := hθex.choose_spec.choose
  have hθ := hθex.choose_spec.choose_spec
  let ℓ := (compactPictureDualPairing (commonDecomposition χg (Pbar).cocharacter
    (Pbar).centralizer_eq) Kd hKd Bg φ φ')⁻¹ • compactPictureDualBilin
      (commonDecomposition χg (Pbar).cocharacter (Pbar).centralizer_eq) Kd hKd Bg φ
  have hℓ : ℓ φ' = 1 := inv_mul_cancel₀ hφ
  let ℓ' := (compactPictureDualPairing (commonDecomposition χg (P').cocharacter
    (P').centralizer_eq) Kd hKd Bg θ θ')⁻¹ • compactPictureDualBilin
      (commonDecomposition χg (P').cocharacter (P').centralizer_eq) Kd hKd Bg θ
  have hℓ' : ℓ' θ' = 1 := inv_mul_cancel₀ hθ
  -- the density, nonvanishing and regularity
  have hdensex := componentDensity_eq_dualRoundTrip C n A hi Q hν hsrc p₁ p₂
    (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω) φ' ℓ hℓ
  have hS := hdensex.1
  have hreg := hdensex.2.choose
  have hdens := hdensex.2.choose_spec
  -- the geometry of the pair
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
  have hdata := DynamicCommonLeviPairPoleData.exists_pairPoleData χg hG Kd hKd (Pbar).cocharacter
      (Pbar).centralizer_eq (Pbar).iwasawa (P').cocharacter (P').centralizer_eq (P').iwasawa hδ
      hδ' hbot hrec hKsplit hK'split (Bg).contragredient hirr hadm bY p₁ p₂ hD₁ hne₁ hD₁Ω hD₂
      hne₂ hD₂Ω hE hneE hE₁ hE₂ hscalar φ' ℓ hℓ θ' ℓ' hℓ' hS hreg
  -- unpack without case analysis on the large goal
  have h₁ := hdata.choose_spec
  have h₂ := h₁.choose_spec
  have h₃ := h₂.choose_spec
  have h₄ := h₃.choose_spec
  have h₅ := h₄.choose_spec
  have h₆ := h₅.choose_spec
  have h₇ := h₆.choose_spec
  exact ⟨φ', ℓ, hℓ, hdata.choose, h₁.choose, h₂.choose, h₃.choose, h₄.choose, h₅.choose,
    h₆.choose, hreg, h₇.1, h₇.2.1, h₇.2.2.1, h₇.2.2.2.1, h₇.2.2.2.2.1, h₇.2.2.2.2.2.1,
    h₇.2.2.2.2.2.2.1, h₇.2.2.2.2.2.2.2, hdens⟩

set_option maxHeartbeats 6400000 in
/-- **Pole data on the smooth dual with a given product.** In the setting of
`exists_dualPoleData`, let `Q` be a regular function with `|Q(y)|² ≤ C |S⁻¹(y)|` at every unitary
parameter `y`, for the fraction `S` extracted from `p₂ ∘ p₁` by every normalized coefficient.
Then there are unitary pole presentations of `p₁` and `p₂` whose unitary poles are both cleared
by `Q`: the cleared quotients have the presentation remainders, free of unitary zeros, as
denominators. -/
theorem exists_dualPoleData_of_sqBound
    {L : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}
    (hν : IsGenericCocharacter i ν)
    (hsrc : SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := L))
    (p₁ : RationalOperatorContinuationData (Domain (Bg).contragredient)
      (Operator (Bg).contragredient))
    (p₂ : RationalOperatorContinuationData (ReverseDomain (Bg).contragredient)
      (ReverseOperator (Bg).contragredient))
    {D₁ D₂ E : Set (unramifiedCharacters (normCharacters χg))}
    (hD₁ : IsOpen D₁) (hne₁ : D₁.Nonempty) (hD₁Ω : D₁ ⊆ Domain (Bg).contragredient)
    (hD₂ : IsOpen D₂) (hne₂ : D₂.Nonempty) (hD₂Ω : D₂ ⊆ ReverseDomain (Bg).contragredient)
    (hE : IsOpen E) (hneE : E.Nonempty)
    (hE₁ : E ⊆ p₁.regularRegion) (hE₂ : E ⊆ p₂.regularRegion)
    (hscalar : ∀ y (hy : y ∈ E), ∃ c : ℂ,
      (p₂.continuedOperator ⟨y, hE₂ hy⟩).comp (p₁.continuedOperator ⟨y, hE₁ hy⟩) =
          c • LinearMap.id ∧
        (p₁.continuedOperator ⟨y, hE₁ hy⟩).comp (p₂.continuedOperator ⟨y, hE₂ hy⟩) =
          c • LinearMap.id)
    (Qr : unramifiedRegularFunctions (normCharacters χg)) (Cr : ℝ) (hCr : 0 ≤ Cr)
    (hbound : ∀ (v : BarPicture) (ℓ : BarPicture →ₗ[ℂ] ℂ) (_ : ℓ v = 1)
      (hreg : RationalFunctionUnitaryRegular Lg hLg
        (continuedCompositeRationalScalar Lg hpg hLg p₁ p₂ (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω)
          v ℓ)⁻¹) (y : Ug),
      ‖Qr.val (unitaryToUnramified Lg y)‖ ^ 2 ≤
        Cr * ‖rationalUnitaryValue Lg hLg _ hreg y‖) :
    ∃ (pres₁ : RationalOperatorPolePresentation Lg p₁.denominator p₁.numerator)
      (pres₂ : RationalOperatorPolePresentation Lg p₂.denominator p₂.numerator)
      (N₁ : unramifiedCharacters (normCharacters χg) → BarPicture →ₗ[ℂ] TargetPicture)
      (N₂ : unramifiedCharacters (normCharacters χg) → TargetPicture →ₗ[ℂ] BarPicture),
      IsPolynomialOperatorOn Set.univ (fun w => N₁ w.val) ∧
      IsPolynomialOperatorOn Set.univ (fun w => N₂ w.val) ∧
      (∀ w, pres₁.factors.remainder.val w • Qr.val w • pres₁.numerator w =
        pres₁.denominator.val w • N₁ w) ∧
      (∀ w, pres₂.factors.remainder.val w • Qr.val w • pres₂.numerator w =
        pres₂.denominator.val w • N₂ w) := by
  let hcof := compactOpenCofinal_of_nonarchimedean (DynamicOppositeStandardIntertwining.levi χg)
  have : SecondCountableTopology (DynamicOppositeStandardIntertwining.levi χg) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hadmBg : (Bg).IsAdmissible := (Dg).squareIntegrable.1
  have hadm : (Bg).contragredient.IsAdmissible :=
    (SmoothRep.isAdmissible_contragredient_iff hcof Bg).mpr hadmBg
  have hirr : (Bg).contragredient.IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff hcof Bg hadmBg).mpr (Dg).irreducible
  -- the invariant form on the smooth dual
  let : MeasurableSpace (DynamicOppositeStandardIntertwining.levi χg ⧸
    Subgroup.center (DynamicOppositeStandardIntertwining.levi χg)) := borel _
  have : BorelSpace (DynamicOppositeStandardIntertwining.levi χg ⧸
    Subgroup.center (DynamicOppositeStandardIntertwining.levi χg)) := ⟨rfl⟩
  let b : InvariantPositiveForm (Bg).representation :=
    squareIntegrableCentralSubgroupForm (Dg).center (Dg).central hcof
      (DynamicOppositeHermitianAdjunctionProof.levi_modularCharacter_eq_one χg hG)
      (Dg).irreducible (Dg).quotientMeasure (Dg).squareIntegrable
  let bY : InvariantPositiveForm (Bg).contragredient.representation :=
    HarishChandraSchwartz.dualInvariantForm b hcof hadmBg
  -- normalized coefficients on the two compact pictures of the smooth dual
  have hx : ∃ x : Bg, x ≠ 0 := by
    have := (Dg).irreducible
    by_contra hn
    push Not at hn
    apply IsSimpleOrder.bot_ne_top (α := Subrepresentation (Bg).representation)
    apply le_antisymm bot_le
    intro w _
    change w = 0
    exact hn w
  let x := hx.choose
  have hx' : x ≠ 0 := hx.choose_spec
  have hφex := exists_compactPictureDualPairing_ne_zero
    (commonDecomposition χg (Pbar).cocharacter (Pbar).centralizer_eq) Kd hKd
    (DynamicOppositeStandardIntertwining.radical_isClosed _)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed _)
    (DynamicCommonLeviCompact.commonProjection_continuous χg (Pbar).cocharacter
      (Pbar).centralizer_eq) (Pbar).iwasawa Bg x hx'
  let φ := hφex.choose
  let φ' := hφex.choose_spec.choose
  have hφ := hφex.choose_spec.choose_spec
  have hθex := exists_compactPictureDualPairing_ne_zero
    (commonDecomposition χg (P').cocharacter (P').centralizer_eq) Kd hKd
    (DynamicOppositeStandardIntertwining.radical_isClosed _)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed _)
    (DynamicCommonLeviCompact.commonProjection_continuous χg (P').cocharacter
      (P').centralizer_eq) (P').iwasawa Bg x hx'
  let θ := hθex.choose
  let θ' := hθex.choose_spec.choose
  have hθ := hθex.choose_spec.choose_spec
  let ℓ := (compactPictureDualPairing (commonDecomposition χg (Pbar).cocharacter
    (Pbar).centralizer_eq) Kd hKd Bg φ φ')⁻¹ • compactPictureDualBilin
      (commonDecomposition χg (Pbar).cocharacter (Pbar).centralizer_eq) Kd hKd Bg φ
  have hℓ : ℓ φ' = 1 := inv_mul_cancel₀ hφ
  let ℓ' := (compactPictureDualPairing (commonDecomposition χg (P').cocharacter
    (P').centralizer_eq) Kd hKd Bg θ θ')⁻¹ • compactPictureDualBilin
      (commonDecomposition χg (P').cocharacter (P').centralizer_eq) Kd hKd Bg θ
  have hℓ' : ℓ' θ' = 1 := inv_mul_cancel₀ hθ
  -- the density, nonvanishing and regularity
  have hdensex := componentDensity_eq_dualRoundTrip C n A hi Q hν hsrc p₁ p₂
    (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω) φ' ℓ hℓ
  have hS := hdensex.1
  have hreg := hdensex.2.choose
  have hdens := hdensex.2.choose_spec
  -- the geometry of the pair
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
  have hdata := DynamicCommonLeviPairPoleData.exists_pairPoleData_of_sqBound χg hG Kd hKd
      (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa (P').cocharacter
      (P').centralizer_eq (P').iwasawa hδ hδ' hbot hrec hKsplit hK'split (Bg).contragredient
      hirr hadm bY p₁ p₂ hD₁ hne₁ hD₁Ω hD₂ hne₂ hD₂Ω hE hneE hE₁ hE₂ hscalar φ' ℓ hℓ θ' ℓ' hℓ'
      hS hreg Qr Cr hCr (hbound φ' ℓ hℓ hreg)
  exact hdata

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
