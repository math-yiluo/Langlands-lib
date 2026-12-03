import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisSurjectivity
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisReductionProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSurjectivityEquivalence
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardThetaFixedFiniteness
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierThetaSupport

/-! # Proof that the source wave-packet inputs give VIII.1.1 at the source compact -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ComplexConjugate
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard RationalSemistandard.FourierInversion

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

/-- Orbit finiteness in every rank gives local orbit finiteness on every
closed model of every semistandard Levi subgroup. -/
theorem allLeviOrbitFiniteness_of_allRanks
    (h : ∀ n, RationalStrictlyLowerRankOrbitFinitenessStatement.{u, uV} n)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    (hi : IsMaximalSplitTorus i) :
    AllLeviOrbitFiniteness.{u, uV} (i := i) := by
  intro p m
  let := m.reductive.isAffineHom
  let : IsAffine m.scheme.X.left := isAffine_of_isAffineHom m.scheme.X.hom
  let := m.reductive.smooth
  exact h _ F m.scheme m.reductive S (semistandardLeviSplitTorus p m.represents)
    (isMaximalSplitTorus_semistandardLeviSplitTorus p m.represents m.closed hi)
    (Nat.lt_succ_self _)

set_option maxHeartbeats 16000000 in
/-- The four source wave-packet inputs give Waldspurger VIII.1.1 at the
source compact and measures. -/
theorem rationalSourceSynthesisSurjectivityReduction :
    RationalSourceSynthesisSurjectivityReductionStatement.{u, uV} := by
  intro h F _ _ _ _ G _ _ hG S i hi ν hν K hK hPK hvertex N _ ρ hρ T _ a ha _ _ _ _ mu _ _ d hmu
    hindex C Q hsynth hspecial hd hQ
  have hcompact : WaldspurgerSourceNormalization.IsSourceCompactAt i K.toSubgroup := by
    let : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
    obtain ⟨Z, D, hA, _, x, hx, _, hKx⟩ := hvertex
    exact ⟨hspecial.2.1, hi, Z, D, x, hA.omegaCompatible, hx, hKx⟩
  have hhaar (p : SemistandardSpectralIndex i) :
      WavePacketPairing.SourceLeviQuotientHaar a mu (K := K) p := by
    unfold WavePacketPairing.SourceLeviQuotientHaar
    rw [hmu p]
    exact (chosenLeviModel p).sourceQuotientHaar_normalized (a p) K hK
  let := sourceAmbientHaar_isMulRightInvariant hG hK
  have hsw : SquareIntegrableWeight (RationalDynamicSource.ambientHaar K hK)
      (rationalXi hK hPK) (rationalHeight (F := F) ρ) := by
    obtain ⟨K0, hK0, _, _, hbasis, hcover, _⟩ := hasSpecialPacketCompact hi ν hG hν
    exact rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound F G hG
      S i hi ν hν K0.toSubgroup K0.isOpen hK0 hbasis hcover
      K.toSubgroup K.isOpen hK hPK N ρ hρ (RationalDynamicSource.ambientHaar K hK)
  have hT : ∀ (p : SemistandardSpectralIndex i)
      (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
      IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
        ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation (mu p) →
      HasTemperedCoefficients (rationalXi hK hPK) (rationalHeight (F := F) ρ)
        ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
          A.obj).representation := fun p A hsq =>
    temperedInductionAt hK hPK ρ A _
      ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) (mu p)
      hG hi hν hspecial hρ hsq
  let hdelta := rationalSemistandardModularNormalization hG hi
  obtain ⟨hinv, -, -, -⟩ :=
    rationalSourceSynthesisHypotheses a ha mu d hG C hi hν hK hPK ρ hsw hT hindex Q
      hd hQ h hρ hvertex hmu
  have ⟨hn, hdense⟩ := rationalSemistandardDensitySign hG hi a ha mu C.presentation Q
  have hinvG : (RationalDynamicSource.ambientHaar K hK).IsInvInvariant :=
    isInvInvariant_of_squareIntegrableWeight hG hK hPK ρ hsw
  have hcov : RationalSemistandardFourierCovarianceStatement hi hν hK hPK ρ hsw
      a ha mu d hdelta hT C :=
    rationalSemistandardFourierCovariance_of_fiberTransport hi hν hK hPK ρ hsw a ha mu d
      hdelta hT C (rationalSemistandardFourierFiberTransport a ha mu d _ C)
  have hranks := rationalSourceRank_of_synthesisInputs h
  have hinj : FourierInjectivityStatement hG hi hν hK hPK ρ hsw a ha mu d hdelta hT :=
    (hranks (relativeRootRank i + 1)).2 F G hG S i hi (Nat.lt_succ_self _) hG S i hi ν hν K hK
      hPK hvertex N ρ hρ hsw T a ha mu d hd hmu hT
  have hlocal : AllLeviOrbitFiniteness.{u, uV} (i := i) :=
    allLeviOrbitFiniteness_of_allRanks (fun n => (hranks n).1) hi
  have hgeo := semistandardSpectralFiniteness F G hG S i hi
  have hfactor (p : SemistandardSpectralIndex i) :
      ∀ g : rationalPoints G, ∃ x : parabolic p, ∃ k : K,
        g = (x : rationalPoints G) * (k : rationalPoints G) := by
    intro g
    obtain ⟨x, k, rfl⟩ := (d p).factorization g
    exact ⟨x, ⟨k.val, hd p ▸ k.property⟩, rfl⟩
  have hcomp := rationalSemistandardNormalLevelFixedComparison_of_factorization K hfactor
  have hS := rationalSemistandardFourierFamilySmoothness hG hi hν hK hPK ρ hsw
    a ha mu d hdelta hT
  have hin (t : RationalSemistandardTheta.{u, uV} a ha mu) :
      ∃ (muL : Measure (levi t.1)) (muU : Measure (radical t.1)) (XiM sigmaM : levi t.1 → ℝ),
        RationalSemistandardFourierAnalyticInputs
          (muG := RationalDynamicSource.ambientHaar K hK) hK hPK ρ
          t.1 (chosenLeviModel t.1) (d t.1)
          (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
          muL muU XiM sigmaM := by
    let m := chosenLeviModel t.1
    let pi := orbitRepresentative m (a t.1) (ha t.1) (mu t.1) t.2
    obtain ⟨XiM, hXiM⟩ := fourierAnalyticAt hK hPK ρ m (d t.1) pi
      (m.splitCenter (a t.1)) (m.splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
      hG hi hν hspecial hρ (hd t.1)
      (orbitRepresentative_isSquareIntegrable m (a t.1) (ha t.1) (mu t.1) t.2)
    exact ⟨_, _, XiM, _, hXiM⟩
  have hsm (f : RationalSchwartzSpace hK hPK ρ) (t : RationalSemistandardTheta.{u, uV} a ha mu) :=
    rationalSemistandardFourierFamily_mem_componentSpace_of_smoothness hG hi hν hK hPK ρ hsw
      a ha mu d hdelta hT hS hin f t
  have hfs := rationalSemistandardFourierFiniteSupport_of_fixedFinite hG hi hν hK hPK ρ hsw
    a ha mu d hdelta hT (finite_rationalSemistandardThetaFixed a ha mu K hK hgeo hcomp hlocal)
  exact (synthesisSurjectivity_iff_smoothSections_and_injectivity hG a ha mu d hindex C Q hK
    hPK ρ hi hν hspecial hd hQ hsynth hsw hdelta hT hcompact hhaar hn hdense hinv hcov).mpr
    ⟨fun f => (rationalSemistandardFourierThetaSmoothFamily hG hi hν hK hPK ρ hsw a ha mu d
      hdelta hT hsm hfs f).property, hinj⟩

end Langlands.HarishChandraSchwartz
