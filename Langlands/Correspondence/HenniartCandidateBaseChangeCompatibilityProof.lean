import Langlands.Correspondence.HenniartCandidateGaloisEquivarianceReductionProof
import Langlands.Correspondence.HenniartCandidateExistenceProof
import Langlands.Correspondence.HenniartCandidateCompatibleWeakBaseChangeReductionProof

/-!
# Compatibility of Henniart's candidate with cyclic base change

Henniart (2000), §§3–4. Candidate existence (`candidateExistence`) and the weak base
change reduction (`candidateCompatibleWeakBaseChangeReduction`) give, for each cyclic
step of prime degree, a weak base change map compatible with the candidate (CI1).
Candidate existence gives (CI2) by Galois equivariance of the rank extension
(`candidateGaloisEquivarianceReduction`).
-/

set_option autoImplicit false

namespace Langlands.Henniart

universe uK uW uV

/-- **Compatibility of Henniart's candidate with cyclic base change of prime degree.**
For every cyclic extension of prime degree, Henniart's candidate admits a weak base
change map compatible with it (CI1), and the rank extension is Galois equivariant
(CI2). -/
theorem candidateBaseChangeCompatibility :
    CandidateBaseChangeCompatibilityStatement.{uK, uW, uV} := by
  intro p _ S
  obtain ⟨Ch, hW, hC⟩ := candidateCompatibleWeakBaseChangeReduction.{uK, uW, uV}
    candidateExistence.{uK, uW, uV, uW, uK} p S
  exact ⟨Ch, hW, hC, candidateGaloisEquivarianceReduction.{uK, uW, uV}
    candidateExistence.{uK, uW, uV, uW, uK} p S⟩

end Langlands.Henniart
