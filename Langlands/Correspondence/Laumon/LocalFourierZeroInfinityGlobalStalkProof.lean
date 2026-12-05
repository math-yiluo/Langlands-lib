import Langlands.Correspondence.Laumon.LocalFourierZeroInfinityGlobalStalkReduction
import Langlands.Correspondence.Laumon.LocalFourierChartComparisonProof

/-!
# The stalk at `(0, ∞')`: proof

`localFourierZeroInfinityGlobalStalk` proves `LocalFourierZeroInfinityGlobalStalkStatement`
(Laumon 1987, Lemme (2.4.2.1)(i), printed p. 162): the reduction
`localFourierZeroInfinityGlobalStalkReduction` applied to the chart comparison
`localFourierChartComparison_proof`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The stalk at `(0, ∞')`** (Laumon 1987, Lemme (2.4.2.1)(i), printed p. 162, with
Définition (2.4.2.3), printed p. 163): for `ψ ≠ 1`, a lisse `F` on `𝔾_m` and a lisse `V` on the
punctured trait at the origin with `F|η₀ ≅ V`, there are a system `S` on the global chart at `∞'`
and a system `T` on the local chart such that degree `-1` of the stalk at the image of the closed
pair `(0, ∞')` of the vanishing cycles of the shifted kernel of `j_!F[1]` is isomorphic to
`F^(0,∞')(V)`, intertwining the arithmetic actions. -/
theorem localFourierZeroInfinityGlobalStalk : LocalFourierZeroInfinityGlobalStalkStatement.{u} :=
  localFourierZeroInfinityGlobalStalkReduction localFourierChartComparison_proof

end Langlands.Henniart.Laumon
