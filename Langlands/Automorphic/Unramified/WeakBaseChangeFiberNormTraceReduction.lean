import Langlands.Automorphic.Unramified.IsobaricSpectralUniqueness
import Langlands.Automorphic.Unramified.NormTrivialDeterminantTwistTrace
import Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceReductionStatement
import Langlands.BaseChange.CyclicNormDeterminant

/-! # Local trace equality from the cyclic cuspidal fibre theorem -/

noncomputable section

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

open Langlands.Unramified
open CuspidalOperatorRealization

/-- Two lower representations with a common weak base change have equal traces, for every
Haar measure, on tests supported at norm determinants. -/
theorem weakBaseChangeFiberNormTraceReduction :
    WeakBaseChangeFiberNormTraceReductionStatement.{uF, uE, uV, uW} := by
  intro hFiber F E _ _ _ _ _ _ _ σ l hcyc r T S S' hBC hBC' D D' v hD hD' hπ hπ' μ _ f hf
  obtain ⟨s, a, hs, ha, hsa⟩ := hBC
  obtain ⟨s', a', hs', ha', hsa'⟩ := hBC'
  have haa' : a.SameEulerPolynomials a' :=
    Filter.Eventually.of_forall fun w hw hw' =>
      congrArg Eigenvalues.eulerPolynomial (ha.eigenvalues_eq ha' w hw hw')
  have : IsGalois F E := hcyc.isGalois
  have : IsCyclic (E ≃ₐ[F] E) := isCyclic_of_orderOf_eq_card σ (by
    rw [IsGalois.card_aut_eq_finrank, hcyc.2.1, hcyc.2.2.2.1])
  obtain ⟨χ, hχ, hclass⟩ := hFiber.of_common_weakBaseChange F E r S.isoClass S'.isoClass
    s s' a' hs hs' (hsa.of_sameEulerPolynomials (SpectralSystem.sameEulerPolynomials_refl s) haa')
    hsa'
  have htwist : S.IsFiniteOrderDeterminantTwist χ S' :=
    IsoClass.isFiniteOrderDeterminantTwist_isoClass_iff.mp hclass
  exact distribution_eq_of_normTrivialDeterminantTwist D D' χ hχ htwist v hD hD' hπ hπ' μ f hf

end Langlands.Automorphic.Unramified
