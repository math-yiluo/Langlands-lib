import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryHolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinementHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SpehBlockHolomorphyProof

/-!
# Archimedean holomorphy of normalized operators for unitary blocks: the proof

Proves Mœglin–Waldspurger 1989, Proposition I.10, over `ℝ` and `ℂ`
(`UnitaryHolomorphyStatement`) by combining the reduction
`unitaryHolomorphyStatement_of_spehBlock_refinement` with the theorems
`spehBlockHolomorphy : SpehBlockHolomorphyStatement` and
`refinementHolomorphy : RefinementHolomorphyStatement`. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- Mœglin–Waldspurger 1989, Proposition I.10, for `GL_N(ℝ)` and `GL_N(ℂ)` follows from the
holomorphy and nonvanishing of the normalized operators for families of Speh-type segment
quotients of discrete series. -/
theorem unitaryHolomorphyStatement_of_spehBlock (hA : SpehBlockHolomorphyStatement) :
    UnitaryHolomorphyStatement :=
  unitaryHolomorphyStatement_of_spehBlock_refinement hA refinementHolomorphy

/-- Mœglin–Waldspurger 1989, Proposition I.10, for `GL_N(ℝ)` and `GL_N(ℂ)`: for unitarizable
blocks presented as products of Speh-type segment quotients `J(δ, -b, b)[v]` with `|v| < 1/2`,
and `ε ≤ 1 - 2|v|` for every piece, if `Re(s_i - s_j) > -ε` for all `i < j`, then every
normalized intertwining operator `N(σ, π, ·)` is holomorphic at `s` and `N(σ, π, s) ≠ 0`. -/
theorem unitaryHolomorphy : UnitaryHolomorphyStatement :=
  unitaryHolomorphyStatement_of_spehBlock spehBlockHolomorphy

end Langlands.NormalizedIntertwining.Archimedean
