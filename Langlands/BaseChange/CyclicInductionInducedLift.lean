import Langlands.BaseChange.CyclicInductionInducedLiftReduction
import Langlands.BaseChange.KappaVanDijk
import Langlands.BaseChange.RadicalConjugationPushforward
import Langlands.BaseChange.CyclicInductionLeviTransferFactor
import Langlands.BaseChange.CyclicInductionLeviLift

/-!
# `κ`-lifts commute with normalized parabolic induction

The module proves `CyclicInductionInducedLiftStatement` (Henniart–Herb 1995, §4.6,
Proposition, and Henniart–Lemaire 2010, 3.7, Proposition). Suppose the admissible block
representations `π_a` and `τ_a` are irreducible and `π_a` is a `κ`-lift of `τ_a` with operator
`A_a` and constant `c_a`. The normalized product induction of the `π_a` is a `κ`-lift of that
of the `τ_a`, with operator `inducedKappaIntertwiner` and constant `κ(h ε)⁻¹ c₁ ⋯ c_r`.
The induced representations may be reducible. See the paired Markdown.
-/

namespace Langlands.BaseChange

/-- **`κ`-lifts and normalized parabolic induction** (Henniart–Herb 1995, §4.6, Proposition,
and Henniart–Lemaire 2010, 3.7, Proposition), without irreducibility of the induced
representations. The proof applies `cyclicInductionInducedLiftReduction` to the `κ`-twisted van
Dijk formula, the radical change of variables over `F` and over `E`, the comparison of transfer
factors on a block Levi subgroup and the `κ`-lift on block Levi subgroups. -/
theorem cyclicInductionInducedLift.{u, v, uV, uW} :
    CyclicInductionInducedLiftStatement.{u, v, uV, uW} :=
  cyclicInductionInducedLiftReduction kappaVanDijk radicalConjugationPushforward
    radicalConjugationPushforward cyclicInductionLeviTransferFactor cyclicInductionLeviLift

end Langlands.BaseChange
