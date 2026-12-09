import Langlands.Correspondence.Laumon.LocalFourierSlopeLessThanOneProof
import Langlands.Correspondence.Laumon.LocalFourierEquivalenceReduction

/-!
# `F^(0,∞')` is an equivalence onto slopes `< 1`

Proof of `LocalFourierEquivalenceStatement` (Laumon (1987), (2.4.3)(i) b)–c), (ii) b), with
(2.5.4)–(2.5.6)): the implication `localFourierEquivalenceReduction` of
`Langlands.Correspondence.Laumon.LocalFourierEquivalenceReduction` applied to
`localFourierLeftComposition`, `localFourierExchangedComposition`, `localFourierSlopeLessThanOne`
(module `Langlands.Correspondence.Laumon.LocalFourierSlopeLessThanOneProof`) and
`localFourierReflectionTateInvariance`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **`F^(0,∞')` is an equivalence onto slopes `< 1`** (Laumon (1987), (2.4.3)(i) b)–c),
(ii) b)): for a nontrivial `ψ` and every compatible system `S`, there is an equivalence from the
arithmetic lisse sheaves at the origin onto those at the dual infinity with all slopes `< 1`
whose functor lifts `F^(0,∞')`, whose inverse is naturally isomorphic to `W ↦ a^* G(W)(1)` for a
lisse lift `G` of `F^(∞',0)`, and which preserves and reflects irreducibility of the arithmetic
monodromy (`LocalFourierEquivalenceStatement`); from `localFourierEquivalenceReduction` and the
proofs of its premises. -/
theorem localFourierEquivalence : LocalFourierEquivalenceStatement.{u} :=
  localFourierEquivalenceReduction localFourierLeftComposition
    localFourierExchangedComposition localFourierSlopeLessThanOne
    localFourierReflectionTateInvariance

end Langlands.Henniart.Laumon
