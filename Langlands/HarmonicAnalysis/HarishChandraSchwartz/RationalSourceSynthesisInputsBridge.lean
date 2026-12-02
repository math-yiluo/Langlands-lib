import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardProperPacketVanishing
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierAnalyticAtProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierRegularityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalSemistandardComparisonProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierCharacterSymmetryProof

/-! # The wave-packet hypotheses of the degree-zero operator from the source inputs -/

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
  (hsw : SquareIntegrableWeight sourceHaar (rationalXi hKc hPK) (rationalHeight (F := F) rho))
  (hT : ∀ (p : SemistandardSpectralIndex i)
    (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
    IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
      ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation (muM p) →
    HasTemperedCoefficients (rationalXi hKc hPK) (rationalHeight (F := F) rho)
      ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj A.obj).representation)

variable [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]
  (hindex : ∀ t, (RenardCartan.splitValuationImage (a t)).FiniteIndex)

set_option hygiene false in
local notation "rs" => C.presentation

variable (Q : ∀ t : Θ, OrbitPacketData (rs t.1)
    (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (muM t.1) t.2))
  (hd : ∀ t, (d t).compact = K) (hQ : ∀ t, (Q t).compact = K)

include hnu hsw hT hd hQ in
/-- The four source inputs give the wave-packet hypotheses of the
degree-zero operator at the source compact. -/
theorem rationalSourceSynthesisHypotheses
    (h : RationalSourceSynthesisInputsStatement.{u, uV})
    (hrho : IsClosedSubgroup rho) (hvertex : WeakExpansion.IsSpecialVertexCompact nu hi K)
    (hmu : ∀ p, muM p = (chosenLeviModel p).sourceQuotientHaar (a p) K hKc) :
    SynthesisInverse.SynthesisInverseStatement hG a ha muM d hindex C Q hKc hPK rho ∧
    GlobalSynthesis.ProperOrbitSymmetryStatement a ha muM d hindex hG rs Q ∧
    GlobalSynthesis.ComponentContinuityStatement hG a ha muM d rs hindex Q K hKc hPK rho ∧
    GlobalSynthesis.ProperPacketConvolutionVanishingStatement hG a ha muM d rs hindex
      Q hKc hPK rho sourceHaar := by
  obtain ⟨hcont, hint, hinv, horbit⟩ := h
  have hspecial : BruhatTits.SpecialCompact.SpecialCompactProperties F i nu K.toSubgroup := by
    let : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
    obtain ⟨Z, D, hA, _, x, hx, hprops, hKx⟩ := hvertex
    exact hKx ▸ hprops
  refine ⟨hinv F G hG S i hi nu hnu K hKc hPK hvertex N rho hrho T a ha muM d hd hmu hindex C Q hQ,
    horbit F G hG S i hi nu hnu K hKc hPK hvertex T a ha muM d hd hmu hindex rs Q hQ,
    hcont F G hG S i hi nu hnu K hKc hPK hvertex N rho hrho T a ha muM d hd hmu hindex rs Q hQ,
    ?_⟩
  let hdelta := rationalSemistandardModularNormalization hG hi
  have hinvG : (RationalDynamicSource.ambientHaar K hKc).IsInvInvariant :=
    isInvInvariant_of_squareIntegrableWeight hG hKc hPK rho hsw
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
  have hin' (t : Θ) (_ : t.1.IsProper) :
      ∃ (muL : Measure (levi t.1)) (muU : Measure (radical t.1)) (XiM sigmaM : levi t.1 → ℝ),
        muU.IsHaarMeasure ∧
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
    exact ⟨_, _, XiM, _, inferInstance, hXiM⟩
  exact GlobalSynthesis.properPacketConvolutionFromFourier hG hi hnu hKc hPK rho a ha muM d rs
    hindex Q hsw hdelta hT rationalCuspidalSemistandardComparison hrho hin'
    (fun f t => by
      obtain ⟨muL, muU, XiM, sigmaM, h⟩ := hin t
      exact hS t muL muU XiM sigmaM h f)
    (hint F G hG S i hi nu hnu K hKc hPK hvertex N rho hrho T a ha muM d hd hmu hindex rs Q hQ)

end Langlands.HarishChandraSchwartz
