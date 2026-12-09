import Langlands.Correspondence.Laumon.LocalFourierExchangedCompositionProof
import Langlands.Correspondence.Laumon.LocalFourierZeroInfinityRankSwanProof
import Langlands.Correspondence.Laumon.LocalFourierSlopeBoundReduction
import Langlands.Correspondence.Laumon.LocalFourierReflectionTateInvarianceProof

/-!
# Slope bound for `F^(0,∞')`

Proof of `LocalFourierSlopeLessThanOneStatement` (Laumon (1987), (2.4.3)(i) b), with
(2.5.4)–(2.5.6)): the implication `localFourierSlopeLessThanOneReduction` of
`Langlands.Correspondence.Laumon.LocalFourierSlopeBoundReduction` applied to
`localFourierLeftComposition` (module `Langlands.Correspondence.Laumon.LocalFourierLeftCompositionProof`),
`localFourierExchangedComposition` (module
`Langlands.Correspondence.Laumon.LocalFourierExchangedCompositionProof`),
`localFourierZeroInfinityRankSwan` (module
`Langlands.Correspondence.Laumon.LocalFourierZeroInfinityRankSwanProof`) and
`localFourierReflectionTateInvariance`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Slope bound for `F^(0,∞')`** (Laumon (1987), (2.4.3)(i) b), with (2.5.4)–(2.5.6)): for a
nontrivial `ψ`, every compatible system `S` and every arithmetic lisse input `V` at the origin,
`F^(0,∞')(V)` is the arithmetic monodromy of a lisse sheaf at the dual infinity all of whose
slopes are `< 1` (`LocalFourierSlopeLessThanOneStatement`); from
`localFourierSlopeLessThanOneReduction` and the proofs of its premises. -/
theorem localFourierSlopeLessThanOne : LocalFourierSlopeLessThanOneStatement.{u} :=
  localFourierSlopeLessThanOneReduction localFourierLeftComposition
    localFourierExchangedComposition localFourierZeroInfinityRankSwan
    localFourierReflectionTateInvariance

end Langlands.Henniart.Laumon
