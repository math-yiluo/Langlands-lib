import Langlands.BaseChange.Unitary.TotallyRealCyclicEtaleGlobalizationReduction
import Langlands.BaseChange.Unitary.UnramifiedCompletionFrobeniusEmbeddingProof
import Langlands.Global.Arithmetic.TotallyRealGrunwaldWangProof

/-! # Totally real cyclic étale globalization -/

namespace Langlands.BaseChange.Unitary

/-- Realize the prescribed unramified cyclic étale algebras and their generators
by a cyclic number field extension split at infinity. -/
theorem totallyRealCyclicEtaleGlobalization :
    TotallyRealCyclicEtaleGlobalizationStatement :=
  totallyRealCyclicEtaleGlobalization_of_grunwaldWang
    Langlands.Global.totallyRealGrunwaldWang unramifiedCompletionFrobeniusEmbedding

end Langlands.BaseChange.Unitary
