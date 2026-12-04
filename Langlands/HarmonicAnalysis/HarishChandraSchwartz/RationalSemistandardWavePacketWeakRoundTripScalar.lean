import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakDensityScalar
import Langlands.Representation.Plancherel.DynamicCommonLeviPairRoundTripValue
import Langlands.BruhatTits.SpecialCompact.SemistandardParabolicSplitting

/-! # The target scalar against the dual round trip on a representative -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

/-! ### Special compacts split along common-Levi parabolics -/

section CommonSplit

open BruhatTits.SpecialCompact
open Langlands.Plancherel.DynamicCommonLeviComposition (commonDecomposition)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

omit [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- A compact with the special-vertex properties for `(S, ν)` is stable under the projection
of `P(ξ)` onto the literal Levi of any `χ` with the centralizer of `ξ`, for every cocharacter
`ξ` of the maximal split torus. -/
theorem commonDecomposition_projection_mem_of_specialCompact (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
    {K : OpenSubgroup (rationalPoints G)}
    (hK : SpecialCompactProperties F i ν (K : Subgroup (rationalPoints G)))
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (ξ : cocharacterLattice S)
    (hψ : Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ i) = Dynamic.centralizer χ)
    (p : Langlands.Plancherel.DynamicOppositeStandardIntertwining.parabolic
      (CommGroupScheme.groupHom ξ ≫ i)) (hp : (p : rationalPoints G) ∈ K) :
    ((commonDecomposition χ _ hψ).projection p : rationalPoints G) ∈ K := by
  have : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
  refine (Langlands.Plancherel.semidirect_compact_split_iff (commonDecomposition χ _ hψ)
    K.toSubgroup).mp (fun m u => ?_) p hp
  have hm : (m : rationalPoints G) ∈
      (Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ i)).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
    rw [hψ]
    exact m.2
  exact mul_mem_iff_of_weylRepresentatives hG hi hν hK.2.2.1 hK.2.2.2 ξ hm u.2

end CommonSplit

/-! ### The identity on an actual representative -/

open Langlands.Aubert.General Langlands.Haar Langlands.Plancherel
open WeylOrbits WeylSections InvariantComparison
open DynamicCommonLeviComposition
open DynamicOppositeStandardIntertwining (normCharacters radical_isClosed)
open DynamicOppositeCanonicalScalar (parabolic_isClosed)
open ActualCommonLeviV3 (unitaryParameter)
open ActualConjugateLeviCoherence (LeviNormalization)
open ActualConjugateLeviV3 (unitaryConjugateParameter)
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
  Langlands.Plancherel.hermitianAdjunctionPointMeasurable
  Langlands.Plancherel.hermitianAdjunctionPointBorel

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

variable {t : Theta} {q : SemistandardSpectralIndex i}
  (n : C.Lift t q) (A : Representatives a ha mu t) (hi : IsMaximalSplitTorus i)

set_option hygiene false in
local notation "r" => C.presentation t.1
set_option hygiene false in
local notation "r'" => C.presentation q
set_option hygiene false in
local notation "Kd" => (d t.1).compact
set_option hygiene false in
local notation "hK" => (d t.1).isCompact
set_option hygiene false in
local notation "hP" => C.centralizer_le t.1
set_option hygiene false in
local notation "g" => (compactPoint hP Kd n : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => ((r).hom ≫ (G.innerIso g).hom)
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
local notation "Domain" => pairFullDomainRegion χg Kd hK
  (Pbar).cocharacter (Pbar).centralizer_eq (P').cocharacter
set_option hygiene false in
local notation "ReverseDomain" => pairFullDomainRegion χg Kd hK
  (P').cocharacter (P').centralizer_eq (Pbar).cocharacter
set_option hygiene false in
local notation "Operator" => DynamicCommonLeviCompact.compactFamily χg hG Kd hK
  (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa
  (P').cocharacter (P').centralizer_eq (P').iwasawa hδ
set_option hygiene false in
local notation "ReverseOperator" => DynamicCommonLeviCompact.compactFamily χg hG Kd hK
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

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))] in
/-- **The target scalar against the dual round trip** (Waldspurger VI.4.1(ii), p. 313).
At a special compact common to all the data, let `Ps` be canonical scalar data for the
target cocharacter on the changed conjugated representative and let `p₁` continue the compact
integral from the opposite parabolic to the target and `p₂` the one from the target back to the
opposite parabolic, on the smooth contragredient. At the trivial character, regular for both,
there are a vector `u` of the target dual compact picture and a functional `ℓ` with `ℓ u = 1`
such that the value of the reciprocal canonical scalar times the coefficient
`ℓ (p₁(1) (p₂(1) u))` of the round trip `p₁ ∘ p₂` is one. -/
theorem targetScalar_unitaryValue_mul_roundTrip
    {L : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}
    (hν : IsGenericCocharacter i ν)
    (hsrc : SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := L))
    (hPK' : ∀ x : rationalPoints G, ∃ p : DynamicOppositeStandardIntertwining.parabolic (r').hom,
      ∃ k : Kd, x = (p : rationalPoints G) * (k : rationalPoints G))
    (hOppK' : ∀ x : rationalPoints G,
      ∃ p : DynamicOppositeStandardIntertwining.oppositeParabolic (r').hom,
      ∃ k : Kd, x = (p : rationalPoints G) * (k : rationalPoints G))
    (Ps : OppositeScalarData (r').hom (Q t).reflection (Q t).centralCharacters hG Kd hK
      hPK' hOppK' Bζ)
    (hreg : RationalFunctionUnitaryRegular Lζ hLζ Ps.scalar⁻¹)
    (p₁ : RationalOperatorContinuationData (Domain (Bg).contragredient)
      (Operator (Bg).contragredient))
    (p₂ : RationalOperatorContinuationData (ReverseDomain (Bg).contragredient)
      (ReverseOperator (Bg).contragredient))
    {w : unramifiedCharacters (normCharacters χg)} (hw : w = 1)
    (h₁ : w ∈ p₁.regularRegion) (h₂ : w ∈ p₂.regularRegion) :
    ∃ (u : DualPicture) (ℓ : DualPicture →ₗ[ℂ] ℂ), ℓ u = 1 ∧
      rationalUnitaryValue Lζ hLζ Ps.scalar⁻¹ hreg 1 *
        p₂.continuedCompositeScalar p₁ u ℓ ⟨w, h₂, h₁⟩ = 1 := by
  have hspecial : BruhatTits.SpecialCompact.SpecialCompactProperties F i ν
      (Kd : Subgroup (rationalPoints G)) := by
    rw [hsrc.2.1 t.1]
    exact hsrc.1
  have hKsplit := fun p hp => commonDecomposition_projection_mem_of_specialCompact hG hi hν
    hspecial χg (r').cocharacter (P').centralizer_eq p hp
  have hK'split := fun p hp => commonDecomposition_projection_mem_of_specialCompact hG hi hν
    hspecial χg (C.presentation (oppositeIndex r')).cocharacter (Pbar).centralizer_eq p hp
  obtain ⟨_, _, _, _, hΛ', hΩ'⟩ := exists_regularizedWeakRepresentativeContinuations C n A hi
  exact DynamicCommonLeviPairRoundTripValue.unitaryValue_mul_roundTrip χg (r').hom
    (Pbar).cocharacter (Q t).reflection (Q t).centralCharacters hG (P').centralizer_eq
    (Pbar).centralizer_eq (oppositeIndex_pointSubgroups C n).1
    (oppositeIndex_pointSubgroups C n).2 Kd hK hPK' hOppK' (Pbar).iwasawa hδ' hδ hKsplit
    hK'split Bg Dg Ps hreg p₁ p₂ hΛ' hΩ' hw h₁ h₂

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
