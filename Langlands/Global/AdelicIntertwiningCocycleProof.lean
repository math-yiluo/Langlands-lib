import Langlands.Global.AdelicIntertwiningContinuationProof
import Langlands.Global.AdelicEisensteinFunctionalEquationProof
import Langlands.Global.AdelicEisensteinPointwiseContinuationProof
import Langlands.Global.AdelicEisensteinGenericInjectivityProof
import Langlands.Global.AdelicIntertwiningCocycleReduction

/-! # Cocycle relation of intertwining operators (proof) -/

universe u

namespace Langlands.Global

/-- **Bernstein–Lapid, Theorem 2.3 (5), number field case.** For `w ∈ W(P, Q)` and
`w' ∈ W(Q, Q'')`, the meromorphic continuations satisfy
`M(w' w, λ) = M(w', wλ) ∘ M(w, λ)` on the common domain of the finite expansions. -/
theorem intertwiningCocycle : IntertwiningCocycleStatement.{u} :=
  intertwiningCocycle_of_inputs eisensteinFunctionalEquation intertwiningMeromorphicContinuation
    eisensteinPointwiseContinuation eisensteinGenericInjectivity

end Langlands.Global
