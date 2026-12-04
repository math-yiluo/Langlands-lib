import Langlands.Correspondence.HenniartCandidateExistenceRestrictedCyclicStatement
import Langlands.Correspondence.HenniartCandidateExistenceExactStabilizerSpacedTCReductionProof
import Langlands.Correspondence.HenniartCandidateCarrierTransport
import Langlands.Automorphic.AssociatedSupercuspidalInductionTCProof
import Langlands.Automorphic.CuspidalComplexParameterBridgeProof
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.Automorphic.Unramified.CyclicWeakInductionSupercuspidalProof
import Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryParityNormalizationProof
import Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryParityUntwistProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerAuxiliaryRankOneProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMackeyProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerParameterUntwistProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerParityInheritanceProof
import Langlands.Global.Arithmetic.HarrisProposition48IsobaricInvarianceProof
import Langlands.Global.Arithmetic.HarrisProposition48MackeyStepProof
import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicDistinctnessProof
import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicPrimeBranchProof
import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicReductionProof
import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicSingletonBranchProof
import Langlands.Global.Factors.HenniartCompositeMapTCProof
import Langlands.Global.Factors.RelativeCertifiedPoleComparisonsTCProof

/-! # Henniart candidate existence from restricted cyclic transfer and geometry -/

set_option autoImplicit false

universe uK uW uV uP uE uQ

namespace Langlands.Henniart

open Langlands.Automorphic Langlands.Automorphic.Unramified
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup
open Langlands.Correspondence
open Langlands.Global.Harris Langlands.Global.PoleComparison

/-- The restricted cyclic inputs and the geometric input with multiplicity
give the spaced exact-stabilizer form of Harris's Proposition 4.8. With the
proved analytic inputs, the single-field construction then gives the
candidate at supercuspidal carrier universe `0`, and carrier transport
moves it to `uV`. -/
theorem candidateExistenceRestrictedCyclic :
    CandidateExistenceRestrictedCyclicStatement.{uK, uW, uV, uP, uE, uQ} := by
  intro hGeometry hInduction hDescent hSupercuspidal hTower hComplex
  have hHarris : Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP} :=
    proposition48RestrictedCyclicReduction.{uK, uP}
      ⟨proposition48ExactStabilizerAuxiliaryRankOne, proposition48AuxiliaryParityNormalization,
        proposition48AuxiliaryParityUntwist, proposition48ExactStabilizerParameterUntwist,
        proposition48MackeyStep, proposition48ExactStabilizerMackeyInheritance,
        proposition48ExactStabilizerParityInheritance, proposition48RestrictedCyclicDistinctness,
        proposition48RestrictedCyclicPrimeBranch, proposition48RestrictedCyclicSingletonBranch,
        hGeometry, cuspidalSpectralRigidity, proposition48IsobaricInvariance,
        hInduction, hDescent, cyclicWeakInductionSupercuspidal, hSupercuspidal, hTower, hComplex,
        cuspidalComplexParameterBridgeTC⟩
  have hCandidate : CandidateExistenceStatement.{uK, uW, 0, uE, uQ} :=
    candidateExistenceExactStabilizerSpacedTCReduction.{uK, uW, uP, uE, uQ}
      hHarris associatedSupercuspidalInductionTC.{0, uW, uP, uP}
      relativeCertifiedPoleComparisonsTC henniartCompositeMapTC
  intro p _ K Q _ _ q
  obtain ⟨W, _, Φ, hΦ⟩ := hCandidate p K Q q
  exact ⟨W, _, LatticeMap.carrierPostcompose.{uK, uW, 0, uV} K Φ, hΦ.1,
    LatticeMap.henniartProperties_carrierPostcompose K Φ hΦ.2⟩

end Langlands.Henniart
