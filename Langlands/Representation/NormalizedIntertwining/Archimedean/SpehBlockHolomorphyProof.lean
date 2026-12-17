import Langlands.Representation.NormalizedIntertwining.Archimedean.SpehBlockHolomorphyReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentDiagramProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientIntertwiningProof

/-! # Holomorphy and nonvanishing of the normalized operators for Speh blocks over `ℝ` and `ℂ` -/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- Mœglin–Waldspurger, Proposition I.10, for Speh blocks over the real and complex fields:
for blocks `J_k = J(δ_k, -c_k/2, c_k/2)` with discrete series `δ_k` and parameters with
`Re(t_k - t_l) > -1` for `k < l`, every normalized operator `N(σ, J, ·)` for `ψ_a` is
holomorphic at `t` and its values there are nonzero. -/
theorem spehBlockHolomorphy : SpehBlockHolomorphyStatement :=
  spehBlockHolomorphyReductionStatement discreteSeriesSegmentDiagram
    segmentQuotientIntertwiningAtPoint

end Langlands.NormalizedIntertwining.Archimedean
