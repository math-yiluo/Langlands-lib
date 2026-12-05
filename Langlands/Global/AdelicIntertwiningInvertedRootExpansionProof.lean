import Langlands.Global.AdelicIntertwiningInvertedRootExpansionAssembly
import Langlands.Global.AdelicIntertwiningContinuationProof
import Langlands.Global.AdelicIntertwiningCocycleProof

/-! # Inverted-root expansion of intertwining operators (proof) -/

universe u

namespace Langlands.Global

/-- **Bernstein–Lapid, Theorem 2.3 (3) and (6) with §8.6, number field case.** For an element
`(n, c)` of `W(P_{I'}, P_J)` between standard parabolics, `M(n, μ) φ'` is a finite combination
of automorphic forms along `P_J` whose coefficients are meromorphic in `μ` with poles only along
the hyperplanes of the roots of `A_{I'}` in `U_{I'}` inverted by `n`. -/
theorem intertwiningInvertedRootExpansion : IntertwiningInvertedRootExpansionStatement.{u} :=
  intertwiningInvertedRootExpansion_of_inputs intertwiningMeromorphicContinuation
    intertwiningCocycle

end Langlands.Global
