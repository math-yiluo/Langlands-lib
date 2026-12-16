import Langlands.BaseChange.Unitary.UniformSimilitudeRegularFundamentalLemma
import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemmaOfGlobalComparisonProof
import Langlands.BaseChange.Unitary.SimilitudeGlobalComparisonInputsProof
import Langlands.BaseChange.Unitary.SimilitudeGlobalRealization
import Langlands.BaseChange.Unitary.SimilitudeRegularUnitFundamentalLemmaProof
import Langlands.BaseChange.Unitary.SimilitudeRegularElementaryMatchingProof
import Langlands.BaseChange.Unitary.SimilitudeSphericalTraceReplacementProof
import Langlands.BaseChange.Unitary.SimilitudeRegularDescentInputsProof
import Langlands.BaseChange.Unitary.SimilitudeSplitRegularFundamentalLemmaProof

/-! # The regular spherical fundamental lemma for unramified unitary similitudes -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- Regular spherical matching in every positive rank, for both field and split coefficients. -/
theorem unramifiedSimilitudeRegularFundamentalLemma :
    UniformSimilitudeRegularFundamentalLemma := by
  intro F _ _ _ _ _ n _ D
  by_cases hM : IsField D.base.M
  · exact unramifiedSimilitudeRegularFundamentalLemmaOfGlobalComparison (F := F)
      (fun _ _ _ _ _ _ => similitudeGlobalRealization) similitudeGlobalComparisonInputs
      (fun _ _ => unramifiedSimilitudeRegularUnitFundamentalLemma)
      (fun _ _ E _ => ⟨unramifiedSimilitudeRegularElementaryMatching E,
        unramifiedSimilitudeSphericalTraceReplacement E, similitudeRegularDescentInputs E⟩) n D hM
  · exact (unramifiedSimilitudeSplitRegularFundamentalLemma D
      (D.isSplit_iff_not_isField.mpr hM)).1

end Langlands.BaseChange.Unitary
