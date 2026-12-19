import Langlands.BaseChange.CertifiedLocalCyclicBaseChange
import Langlands.BaseChange.SigmaLiftUniqueness
import Langlands.Correspondence.HenniartCandidateBaseChangeTwistReductionProof
import Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeCompatibilityReductionProof
import Langlands.Correspondence.HenniartCertifiedCyclicBaseChangeTwistEquivarianceProof

/-! # Weak cyclic base change compatible with Henniart's candidate -/

namespace Langlands.Henniart

universe uK uW uV

/-- Assuming candidate existence, each cyclic prime-degree step has a single
weak base-change map compatible with the candidate in every rank. -/
theorem candidateCompatibleWeakBaseChangeReduction :
    CandidateCompatibleWeakBaseChangeReductionStatement.{uK, uW, uV} := by
  intro hExists p _ S
  obtain ⟨Ch, hWeak, hCertified⟩ := BaseChange.certifiedLocalCyclicBaseChange.{uK, uV} p S
  have : Finite S.Gal := Nat.finite_of_card_ne_zero S.card_prime.ne_zero
  have : Nontrivial S.Gal := Finite.one_lt_card_iff_nontrivial.mp S.card_prime.one_lt
  obtain ⟨σ, hσ⟩ := exists_ne (1 : S.Gal)
  have hTwist := certifiedCyclicBaseChangeTwistEquivariance
    BaseChange.sigmaLiftUniqueness.{uK, uK, uV, max uK uV, max uK uV} p S Ch σ hσ
    (hCertified σ hσ)
  have hFinite := candidateFiniteImageBaseChangeCompatibilityReduction.{uK, uW, uV}
    hExists p S Ch hWeak hCertified
  exact ⟨Ch, hWeak, candidateBaseChangeTwistReduction hExists p S Ch hTwist hFinite⟩

end Langlands.Henniart
