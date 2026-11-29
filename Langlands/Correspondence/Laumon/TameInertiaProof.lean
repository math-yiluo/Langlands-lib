import Langlands.Correspondence.Laumon.CompletionGaloisProof
import Langlands.Correspondence.Laumon.CompletionRamificationProof
import Langlands.Correspondence.Laumon.TameInertiaComparison

/-! # The tame inertia quotient of a Laurent-series field -/

namespace Langlands.Henniart.Laumon

universe u

/-- For a finite field `k`, the prime-to-characteristic roots of the uniformizer
give the topological tame inertia quotient on the Galois and Weil sides, with
conjugation acting through its action on the roots of unity. -/
theorem localTameInertiaQuotient : LocalTameInertiaQuotientStatement.{u} :=
  localTameInertiaQuotient_of_completion henselianCompletionGalois
    henselianCompletionRamification

end Langlands.Henniart.Laumon
