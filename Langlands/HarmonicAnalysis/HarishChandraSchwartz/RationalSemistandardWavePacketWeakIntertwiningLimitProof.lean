import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningLimit
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularConull
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRoundTripScalar

/-! # The right limit of the regularized weak intertwining sum -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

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

/-- The scalar identity behind the limit: if `v j = 1` then `g⁻¹ c X = c v (g⁻¹ j X)`. -/
private theorem inv_mul_mul_eq_of_mul_eq_one {c v g j X : ℂ} (h : v * j = 1) :
    g⁻¹ * c * X = c * v * (g⁻¹ * j * X) := by
  linear_combination (-(g⁻¹ * c * X)) * h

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

/-- The gamma constant of a presentation depends only on the compact subgroup. -/
private theorem gammaReal_congr {p : SemistandardSpectralIndex i}
    (r : CocharacterPresentation hG p) {L₁ L₂ : OpenSubgroup (rationalPoints G)} (h : L₁ = L₂)
    (h₁ : IsCompact (L₁ : Set (rationalPoints G))) (h₂ : IsCompact (L₂ : Set (rationalPoints G))) :
    SourceConstants.gammaReal r L₁ h₁ = SourceConstants.gammaReal r L₂ h₂ := by
  subst h
  rfl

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

variable (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

/-- **The limit on a regular representative** (Waldspurger VI.4.1(ii), p. 313). At a special
compact common to all the data, if the conjugated inducing object of `A` has continuations of the
forward operator and of the dual round trip that are regular at the trivial parameter, then the
density at the class of `A` times the density-free Weyl term tends, as the parameter decreases to
zero, to the source scalar `γ(G|M) c(G|M)²` times the normalized Weyl coefficient. -/
theorem tendsto_componentDensity_mul_fiber_of_regular
    {L : OpenSubgroup (rationalPoints G)} (hL : IsCompact (L : Set (rationalPoints G)))
    {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
    (hsrc : SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := L))
    (hA : RegularRepresentative C n hi A) (v : Sections t) (m : levi q) :
    Tendsto (fun ε : ℝ => GlobalForm.componentDensity hG a ha mu C.presentation Q t
        (GlobalSynthesis.componentOrbitPoint a ha mu t A) *
        regularizedWeakIntertwiningFiber C n A hi v m ε) (𝓝[>] 0)
      (𝓝 (sourceWeylScale hG C.presentation hL t.1 • constantTermWeylFiber C n v A (1, 1) m)) := by
  obtain ⟨p₀, p₁, p₂, h₀, h₁, h₂⟩ := hA
  have hw : (z)⁻¹ = 1 := by
    rw [trivialParameter_eq_one C n, inv_one]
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
  obtain ⟨hreg, hdens⟩ := componentDensity_eq_targetScalar C n A Q hν hi hsrc hPK' hOppK' Ps
  obtain ⟨u, ℓ, hℓ, hround⟩ := targetScalar_unitaryValue_mul_roundTrip C n A hi Q hν hsrc
    hPK' hOppK' Ps hreg p₁ p₂ hw h₁ h₂
  have hlim := tendsto_regularizedWeakIntertwiningFiber_of_regularGerm C n A hi p₀ p₁ p₂ u ℓ hℓ
    h₀ h₁ h₂ v m
  have hgam : SourceConstants.gammaReal r Kd hKd = SourceConstants.gammaReal r L hL :=
    gammaReal_congr r (hsrc.2.1 t.1) hKd hL
  have hc : plancherelDensityConstant i (r).cocharacter (Q t).compact (Q t).isCompact =
      plancherelDensityConstant i (r).cocharacter L hL :=
    SourceConstants.plancherelDensityConstant_congr (i := i) _ (hsrc.2.2 t) _ hL
  have hscale : (sourceWeylScale hG C.presentation hL t.1 : ℂ) =
      ((SourceConstants.gammaReal r Kd hKd : ℂ))⁻¹ *
        (plancherelDensityConstant i (r).cocharacter (Q t).compact (Q t).isCompact : ℂ) := by
    rw [hgam, hc]
    change ((SourceConstants.gammaReal r L hL * (SourceConstants.cReal r L hL) ^ 2 : ℝ) : ℂ) = _
    rw [gammaReal_mul_cReal_sq r L hL, Complex.ofReal_mul, Complex.ofReal_inv]
  convert hlim.const_mul (GlobalForm.componentDensity hG a ha mu C.presentation Q t
    (GlobalSynthesis.componentOrbitPoint a ha mu t A)) using 2
  rw [hdens, Complex.real_smul, hscale]
  exact inv_mul_mul_eq_of_mul_eq_one hround

/-- The limit of `tendsto_componentDensity_mul_fiber_of_regular` at an orbit point, with the
representative chosen in the definitions of the intertwining term and of the orbit coefficient. -/
theorem tendsto_componentDensity_mul_term_of_regular
    {L : OpenSubgroup (rationalPoints G)} (hL : IsCompact (L : Set (rationalPoints G)))
    {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
    (hsrc : SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := L))
    (ω : GlobalForm.OrbitPoint a ha mu t)
    (hω : RegularRepresentative C n hi
      (Classical.choose (GlobalSynthesis.componentOrbitPoint_surjective a ha mu t ω)))
    (v : Sections t) (m : levi q) :
    Tendsto (fun ε : ℝ => GlobalForm.componentDensity hG a ha mu C.presentation Q t ω *
        commonLeviRegularizedWeakIntertwiningTerm C hi n v m ω ε) (𝓝[>] 0)
      (𝓝 (sourceWeylScale hG C.presentation hL t.1 • constantTermWeylOrbit C n v ω 1 m)) := by
  have h := tendsto_componentDensity_mul_fiber_of_regular C n _ hi Q hL hν hsrc hω v m
  rw [Classical.choose_spec (GlobalSynthesis.componentOrbitPoint_surjective a ha mu t ω)] at h
  exact h

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections InvariantComparison
open DynamicCommonLeviComposition
open DynamicOppositeStandardIntertwining (normCharacters)
open ActualCommonLeviV3 (unitaryParameter)
open ActualConjugateLeviCoherence (LeviNormalization)
open ActualConjugateLeviV3 (unitaryConjugateParameter)
open UnramifiedOperatorFamily
open RationalPlancherelDensity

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

/-! The final theorem uses exactly the variable layout of the statement module
`RationalSemistandardWavePacketWeakIntertwiningLimit`. -/

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))
  {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  {ν : cocharacterLattice S}
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **The limit of the regularized weak intertwining sum** (Waldspurger VI.4.1(ii), equation (10)
and the identification on p. 313). At almost every orbit point the density-weighted
intertwining sum tends, as the parameter decreases to zero, to the normalized comparison sum
multiplied by the source scalar `γ(G|M) c(G|M)²`. -/
theorem commonLeviRegularizedWeakIntertwiningLimit :
    CommonLeviRegularizedWeakIntertwiningLimitStatement C hindex Q hK hPK ρ hi := by
  intro hν _ _ hsrc _ _ t q _ _ W lift _ v m
  have := hG.finite_relativeWeylGroup i hi
  have : Finite W :=
    show Finite (SemistandardWeylConjugacyQuotient i t.1.toLevi q.toLevi (C.centralizer_le t.1))
      from inferInstance
  have hae : ∀ᵐ ω ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t,
      ∀ w : W, RegularRepresentative C (lift w) hi
        (Classical.choose (GlobalSynthesis.componentOrbitPoint_surjective a ha mu t ω)) :=
    ae_all_iff.mpr fun w => ae_regularRepresentative C (lift w) hi hindex
  filter_upwards [hae] with ω hω
  unfold semistandardWeylConjugacySum
  rw [Finset.smul_sum]
  exact tendsto_finsetSum _ fun w _ =>
    tendsto_componentDensity_mul_term_of_regular C (lift w) hi Q hK hν hsrc ω (hω w) v m

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
