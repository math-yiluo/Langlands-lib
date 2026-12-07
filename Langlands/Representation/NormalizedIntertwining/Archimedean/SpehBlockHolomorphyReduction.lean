import Langlands.Representation.NormalizedIntertwining.Archimedean.SpehBlockHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientIntertwining

/-!
# Reduction of MW Proposition I.10 for Speh blocks to Lemma I.8

Mœglin–Waldspurger (1989), §I.10, p. 639, for `F = ℝ` and `F = ℂ`: the proof of the
Proposition for Speh blocks `J(δ_k, -c_k/2, c_k/2)` from Lemma I.8 (ii) for discrete series and
the identification of `N(σ', J, ·)` with the operator `N_{σ'}(·)` of that lemma, with `σ'`
read as the permutation of the segment factors moving each segment whole. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

/-- MW §I.10, p. 639: Lemma I.8 (ii) for discrete series
(`DiscreteSeriesSegmentDiagramStatement`) and the identification at a point of the normalized
operator of segment quotients with the operator `N_σ` of that lemma
(`SegmentQuotientIntertwiningAtPointStatement`) give MW Proposition I.10 for Speh blocks
(`SpehBlockHolomorphyStatement`), for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def SpehBlockHolomorphyReductionStatement : Prop :=
  DiscreteSeriesSegmentDiagramStatement → SegmentQuotientIntertwiningAtPointStatement →
    SpehBlockHolomorphyStatement

end Langlands.NormalizedIntertwining.Archimedean
