import Langlands.Correspondence.Laumon.FourierFiniteCycleRankInputs
import Langlands.Correspondence.Laumon.FourierFiniteCyclesProof
import Langlands.Correspondence.Laumon.FourierLocalRankProof

/-!
# The rank of the vanishing cycles at a finite target point

Proof of `FourierFiniteCycleRankStatement` (Laumon 1987, (2.3.2) and Corollaire (2.3.2.3),
pp. 159–160): the implication `fourierFiniteCycleRank_of_inputs` applied to the comparison of
vanishing cycles `fourierFiniteVanishingCycles` (Proposition (2.3.2.1)) and the local rank
formulas `fourierLocalRank` (Proposition (2.3.1.1)).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The rank of the vanishing cycles at a finite target point** (Laumon 1987, (2.3.2) and
Corollaire (2.3.2.3), p. 160). For `ψ ≠ 1` and `K` with perverse Weil realization, the degree
`−1` vanishing cycles of `K' = FTψ(K)` at a point `a` of `A'` and of `B_K[1]` at `(∞, s̄)` are
finite-dimensional of the same dimension `r`, which equals the signed stalk rank of `K'` at the
closed point under `a` minus its signed generic rank, and is given by the slope invariants of
the local monodromy of `K` at `∞` for `a ≠ 0` and for `a = 0`. -/
theorem fourierFiniteCycleRank : FourierFiniteCycleRankStatement.{u} :=
  fourierFiniteCycleRank_of_inputs fourierFiniteVanishingCycles fourierLocalRank

end Langlands.Henniart.Laumon
