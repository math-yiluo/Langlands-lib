import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscretePairTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningMajorantIntegrabilityProof

/-!
# Holomorphy of the normalized operator for a pair of discrete series

Moeglin–Waldspurger (1989), Lemma I.4 (ii), over `ℝ` and over `ℂ`: for two discrete series
blocks with parameters `t_0`, `t_1` and `Re(s_0 - s_1) - (t_0 + t_1) ∉ ℤ`, the normalized
intertwining operator `N(σ, δ, ·)` is holomorphic at `s` for every `σ ∈ S_2`. See the paired
Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- **Moeglin–Waldspurger, Lemma I.4 (ii).** The archimedean normalized intertwining operator
for a pair of discrete series blocks is holomorphic off the excluded lattice, over `ℝ` and
over `ℂ`. -/
theorem discretePairHolomorphy : DiscretePairHolomorphyStatement :=
  discretePairHolomorphyStatement_of_majorant intertwiningMajorantIntegrability.1

end Langlands.NormalizedIntertwining.Archimedean
