import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardDegreeZeroCentralFinite
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalProjectedLevelOrbitFiniteness
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceProperFourierKernelProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalConjugationIntegrabilityAssembly
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalConjugationBoundProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CentralProjectionFamily

import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierAnalyticAtProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierRegularityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardNormalLevelFixedComparisonProof
import Langlands.GroupScheme.Rational.SemistandardSpectralFinitenessProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardDensitySignProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSurjectivityEquivalence

/-! # Finite projected levels from the source-normalized degree-zero operator -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ComplexConjugate
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard RationalSemistandard.FourierInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

local instance sourceDegreeZeroCompactOpen : Nonempty (CompactOpenSubgroup (rationalPoints G)) :=
  ⟨Langlands.BruhatTits.rationalPointCompactOpenSubgroup F G⟩

local instance sourceDegreeZeroParabolicLC (p : SemistandardSpectralIndex i) :
    LocallyCompactSpace (parabolic p) :=
  (isClosed_parabolic p).locallyCompactSpace

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  (a : ∀ t, (T t).toGrp ⟶ (chosenLeviModel t).scheme)
  (ha : ∀ t, IsSplitComponent (a t))
  [∀ t, ((chosenLeviModel t).splitCenter (a t)).Normal]
  [∀ t, MeasurableSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  (muM : ∀ t, Measure (levi t ⧸ (chosenLeviModel t).splitCenter (a t)))
  [∀ t, (muM t).IsHaarMeasure] [∀ t, (muM t).IsInvInvariant]
  (d : ∀ t : SemistandardSpectralIndex i, CompactData t)
  (hG : IsConnectedReductive G)
  (C : WeylSectionComparisonData.{u, uV} a ha muM d hG)

set_option hygiene false in
set_option quotPrecheck false in
local notation "Θ" => RationalSemistandardTheta.{u, uV} a ha muM

variable {nu : cocharacterLattice S}
  (hi : IsMaximalSplitTorus i) (hnu : IsGenericCocharacter i nu)
  {K : OpenSubgroup (rationalPoints G)} (hKc : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i nu ∅) (K : Subgroup (rationalPoints G)))
  {N : ℕ} [Nonempty (Fin N)] (rho : MatrixRepresentation G (Fin N))

set_option hygiene false in
local notation "sourceHaar" => RationalDynamicSource.ambientHaar K hKc

variable [(RationalDynamicSource.ambientHaar K hKc).IsMulRightInvariant]
  [(RationalDynamicSource.ambientHaar K hKc).IsInvInvariant]
  (hsw : SquareIntegrableWeight sourceHaar (rationalXi hKc hPK) (rationalHeight (F := F) rho))
  (hT : ∀ (p : SemistandardSpectralIndex i)
    (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
    IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
      ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation (muM p) →
    HasTemperedCoefficients (rationalXi hKc hPK) (rationalHeight (F := F) rho)
      ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj A.obj).representation)

set_option hygiene false in
local notation "hdelta" => rationalSemistandardModularNormalization hG hi

set_option hygiene false in
local notation "Schwartz" => RationalSchwartzSpace hKc hPK rho

set_option hygiene false in
local notation "fourier" =>
  rationalSemistandardFourierFamily hG hi hnu hKc hPK rho hsw a ha muM d hdelta hT

variable (hlow : RationalStrictlyLowerRankOrbitFinitenessStatement.{u, uV} (relativeRootRank i))
  [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]
  (hindex : ∀ t, (RenardCartan.splitValuationImage (a t)).FiniteIndex)

set_option hygiene false in
local notation "rs" => C.presentation

variable (Q : ∀ t : Θ, OrbitPacketData (rs t.1)
    (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (muM t.1) t.2))
  (hmem : GlobalSynthesis.SchwartzMembershipStatement hG a ha muM d rs hindex Q K hKc hKc hPK rho)
  (hd : ∀ t, (d t).compact = K) (hQ : ∀ t, (Q t).compact = K)

set_option hygiene false in
local notation "hfiber" => semistandardSpectralFiberFiniteness.{u}

set_option hygiene false in
local notation "properFourier" =>
  rationalSemistandardProperFourier hG hi hnu hKc hPK rho hsw a ha muM d hdelta hT

set_option maxHeartbeats 2600000 in
include hlow hmem hd hQ in
/-- At the common source compact, strictly smaller-rank injectivity gives
cuspidality of the degree-zero range, and the wave-packet hypotheses give the
six laws of the degree-zero operator. -/
theorem rationalSourceDegreeZeroOperator_of_synthesis
    (hrho : IsClosedSubgroup rho) (hvertex : WeakExpansion.IsSpecialVertexCompact nu hi K)
    (hmu : ∀ p, muM p = (chosenLeviModel p).sourceQuotientHaar (a p) K hKc)
    (hlower : RationalStrictlyLowerRankSourceFourierInjectivityStatement.{u, uV}
      (relativeRootRank i))
    (hinv : SynthesisInverse.SynthesisInverseStatement hG a ha muM d hindex C Q hKc hPK rho)
    (hcovariance : RationalSemistandardFourierCovarianceStatement hi hnu hKc hPK rho hsw
      a ha muM d hdelta hT C)
    (hchar : SemistandardInducedCharacterSymmetryStatement hG hi hnu hKc hPK rho
      a ha muM d hsw hT)
    (horbit : GlobalSynthesis.ProperOrbitSymmetryStatement a ha muM d hindex hG rs Q)
    (hcont : GlobalSynthesis.ComponentContinuityStatement hG a ha muM d rs hindex Q K hKc hPK
      rho)
    (hvanish : GlobalSynthesis.ProperPacketConvolutionVanishingStatement hG a ha muM d rs hindex
      Q hKc hPK rho sourceHaar)
    (hKρ : K.toSubgroup ≤ rationalHeightSubgroup (F := F) rho) :
    ∃ P : Schwartz →ₗ[ℂ] Schwartz, IsRationalDegreeZeroOperator hKc hPK rho sourceHaar P := by
  have ⟨hspecial, hcompact⟩ :
      BruhatTits.SpecialCompact.SpecialCompactProperties F i nu K.toSubgroup ∧
        WaldspurgerSourceNormalization.IsSourceCompactAt i K.toSubgroup := by
    let : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
    obtain ⟨Z, D, hA, _, x, hx, hprops, hKx⟩ := hvertex
    have hspecial : BruhatTits.SpecialCompact.SpecialCompactProperties F i nu K.toSubgroup :=
      hKx ▸ hprops
    exact ⟨hspecial, ⟨hspecial.2.1, hi, Z, D, x, hA.omegaCompatible, hx, hKx⟩⟩
  have hhaar (p : SemistandardSpectralIndex i) :
      WavePacketPairing.SourceLeviQuotientHaar a muM (K := K) p := by
    unfold WavePacketPairing.SourceLeviQuotientHaar
    rw [hmu p]
    exact (chosenLeviModel p).sourceQuotientHaar_normalized (a p) K hKc
  have ⟨hn, hdense⟩ := rationalSemistandardDensitySign hG hi a ha muM rs Q
  have hinverse := rationalSemistandardDegreeZeroInverseInput_of_synthesisInverse a ha muM d hG C
    hi hnu hKc hPK rho hdelta hT hindex hfiber Q hmem hspecial hd hQ hsw hcompact hhaar hn hdense hinv
  have hcov (f : Schwartz) : IsWeylInvariant C (fourier f) :=
    isWeylInvariant_fourierFamily_of_covariance hG a ha muM d C hKc hPK rho
      hi hnu hd hsw hdelta hT hhaar hcovariance f
  have hgeo := semistandardSpectralFiniteness F G hG S i hi
  have hfactor (p : SemistandardSpectralIndex i) :
      ∀ g : rationalPoints G, ∃ x : parabolic p, ∃ k : K,
        g = (x : rationalPoints G) * (k : rationalPoints G) := by
    intro g
    obtain ⟨x, k, rfl⟩ := (d p).factorization g
    exact ⟨x, ⟨k.val, hd p ▸ k.property⟩, rfl⟩
  have hcomp := rationalProperSemistandardNormalLevelFixedComparison_of_full K
    (rationalSemistandardNormalLevelFixedComparison_of_factorization K hfactor)
  have hsplit := semistandardProperSplitComparison_of_dynamicCoverage
    semistandardSpectralDynamicCoverage
  have hS := rationalSemistandardFourierFamilySmoothness hG hi hnu hKc hPK rho hsw
    a ha muM d hdelta hT
  have hin (t : Θ) :
      ∃ (muL : Measure (levi t.1)) (muU : Measure (radical t.1)) (XiM sigmaM : levi t.1 → ℝ),
        RationalSemistandardFourierAnalyticInputs (muG := sourceHaar) hKc hPK rho
          t.1 (chosenLeviModel t.1) (d t.1)
          (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (muM t.1) t.2)
          muL muU XiM sigmaM := by
    let m := chosenLeviModel t.1
    let pi := orbitRepresentative m (a t.1) (ha t.1) (muM t.1) t.2
    obtain ⟨XiM, hXiM⟩ := fourierAnalyticAt hKc hPK rho m (d t.1) pi
      (m.splitCenter (a t.1)) (m.splitCenter_le_center (a t.1) (ha t.1)) (muM t.1)
      hG hi hnu hspecial hrho (hd t.1)
      (orbitRepresentative_isSquareIntegrable m (a t.1) (ha t.1) (muM t.1) t.2)
    exact ⟨_, _, XiM, _, hXiM⟩
  have hdetect : LinearMap.ker properFourier = rationalCuspidalSubmodule hKc hPK rho := by
    ext f
    exact sourceProperFourierKernel hKc hPK rho a ha muM d hG hi hnu hsw hT
      hrho hvertex hd hmu hlower f
  have hcomparison := rationalSemistandardDegreeZeroKernelComparison_of_detection a ha muM d
    hG C hi hnu hKc hPK rho hsw hdelta hT hgeo hcomp hlow hS hin hsplit hcov rs hindex Q
    K hKc hfiber hmem hspecial hd hQ hinverse hdetect
  let : CompactSpace (K : Subgroup (rationalPoints G)) := isCompact_iff_compactSpace.mp hKc
  have hw := rationalConvolutionWeights K.isOpen hKc hPK rho hG hi hnu hKρ hsw
  let degreeZero := rationalSemistandardDegreeZero a ha muM d hG C hi hnu hKc hPK rho hsw hdelta hT
    hgeo hcomp hlow hS hin hsplit hcov rs hindex Q K hKc hfiber hmem hspecial hd hQ
  have hoperator : IsRationalDegreeZeroOperator hKc hPK rho sourceHaar degreeZero :=
    ⟨rationalSemistandardDegreeZero_rangeLaw_of_kernelComparison a ha muM d hG C hi hnu hKc hPK
        rho hsw hdelta hT hgeo hcomp hlow hS hin hsplit hcov rs hindex Q K hKc hfiber hmem
        hspecial hd hQ hcomparison,
      rationalSemistandardDegreeZero_translationLaw a ha muM d hG C hi hnu hKc hPK rho hsw hdelta
        hT hgeo hcomp hlow hS hin hsplit hcov rs hindex Q K hKc hfiber hmem hspecial hd hQ,
      rationalSemistandardDegreeZero_conjLaw a ha muM d hG C hi hnu hKc hPK rho hsw hdelta hT
        hgeo hcomp hlow hS hin hsplit hcov rs hindex Q K hKc hfiber hmem hspecial hd hQ hchar horbit,
      rationalSemistandardDegreeZero_checkLaw a ha muM d hG C hi hnu hKc hPK rho hsw hdelta hT
        hgeo hcomp hlow hS hin hsplit hcov rs hindex Q K hKc hfiber hmem hspecial hd hQ hchar horbit,
      rationalSemistandardDegreeZero_twistLaw a ha muM d hG C hi hnu hKc hPK rho hsw hdelta hT
        hgeo hcomp hlow hS hin hsplit hcov rs hindex Q K hKc hfiber hmem hspecial hd hQ hchar horbit,
      rationalSemistandardDegreeZero_leftConvolutionLaw a ha muM d hG C hi hnu hKc hPK rho hsw
        hdelta hT hgeo hcomp hlow hS hin hsplit hcov rs hindex Q K hKc hfiber hmem hspecial hd hQ
        hw hcont hvanish⟩
  exact ⟨degreeZero, hoperator⟩

omit [(RationalDynamicSource.ambientHaar K hKc).IsMulRightInvariant]
  [(RationalDynamicSource.ambientHaar K hKc).IsInvInvariant] in
include hG hi hnu in
/-- The local VIII.4.1 argument: a degree-zero operator for the source Haar
measure gives finite projected cuspidal levels for the same Schwartz
realization. -/
theorem rationalCuspidalProjectedLevelsFiniteAt_of_degreeZeroOperator
    (hrho : IsClosedSubgroup rho)
    {P : Schwartz →ₗ[ℂ] Schwartz}
    (hoperator : IsRationalDegreeZeroOperator hKc hPK rho sourceHaar P) :
    RationalCuspidalProjectedLevelsFiniteAt hKc hPK rho := by
  have hSV := CuspidalSupport.rationalSpecialVertexCompactInputs_of_jointBasis
    BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence
  have h32 := rationalCuspidalConjugationIntegrability_of_bound_and_jointSpecialCompactBasis
    rationalCuspidalConjugationBound BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence
  intro Z s hs muA _ χ H hH
  exact (hoperator.centralLevelSpan_eq_image_and_finiteDimensional hKc hPK rho rationalSplitCenterHeight
    (rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound) hSV h32 hG hi hnu hrho hs muA
    χ.val.toMonoidHom χ.val.continuous (isUnitaryCharacter_of_mem_unitaryCharacters χ) H hH).2

set_option maxHeartbeats 2600000 in
include hlow hmem hd hQ in
/-- At the common source compact, strictly smaller-rank injectivity and the
wave-packet hypotheses give finite projected cuspidal levels for the same
Schwartz realization. -/
theorem rationalSourceProjectedLevelsFinite_of_synthesis
    (hrho : IsClosedSubgroup rho) (hvertex : WeakExpansion.IsSpecialVertexCompact nu hi K)
    (hmu : ∀ p, muM p = (chosenLeviModel p).sourceQuotientHaar (a p) K hKc)
    (hlower : RationalStrictlyLowerRankSourceFourierInjectivityStatement.{u, uV}
      (relativeRootRank i))
    (hinv : SynthesisInverse.SynthesisInverseStatement hG a ha muM d hindex C Q hKc hPK rho)
    (hcovariance : RationalSemistandardFourierCovarianceStatement hi hnu hKc hPK rho hsw
      a ha muM d hdelta hT C)
    (hchar : SemistandardInducedCharacterSymmetryStatement hG hi hnu hKc hPK rho
      a ha muM d hsw hT)
    (horbit : GlobalSynthesis.ProperOrbitSymmetryStatement a ha muM d hindex hG rs Q)
    (hcont : GlobalSynthesis.ComponentContinuityStatement hG a ha muM d rs hindex Q K hKc hPK
      rho)
    (hvanish : GlobalSynthesis.ProperPacketConvolutionVanishingStatement hG a ha muM d rs hindex
      Q hKc hPK rho sourceHaar)
    (hKρ : K.toSubgroup ≤ rationalHeightSubgroup (F := F) rho) :
    RationalCuspidalProjectedLevelsFiniteAt hKc hPK rho := by
  obtain ⟨P, hoperator⟩ := rationalSourceDegreeZeroOperator_of_synthesis a ha muM d hG C hi hnu
    hKc hPK rho hsw hT hlow hindex Q hmem hd hQ hrho hvertex hmu hlower hinv hcovariance hchar
    horbit hcont hvanish hKρ
  exact rationalCuspidalProjectedLevelsFiniteAt_of_degreeZeroOperator hG hi hnu hKc hPK rho
    hrho hoperator

end Langlands.HarishChandraSchwartz
