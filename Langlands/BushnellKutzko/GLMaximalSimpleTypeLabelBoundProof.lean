import Langlands.BushnellKutzko.GLMaximalSimpleTypeLabelBoundStatement
import Langlands.BushnellKutzko.MaximalTypeLevelZeroLabels
import Langlands.BushnellKutzko.MaximalTypePositiveDepthLabels

/-! # Proof of the label bound for maximal simple types (BK94 (3.7)–(3.8)) -/

namespace Langlands.BushnellKutzko

universe uF uρ

/-- Maximal simple type pairs in `GL_N(F)` admit labels whose fibers lie in single
conjugacy classes: extended labels with `e(p) = 1` in positive depth, and degenerate labels
at level zero. -/
theorem glMaximalSimpleTypeLabelBound : GLMaximalSimpleTypeLabelBoundStatement.{uF, uρ} := by
  intro F _ _ _ _ N hN
  dsimp only
  constructor
  · intro t m _ _ hm
    exact exists_maximalPositiveDepthLabelMap (F := F) hN hm
  · exact exists_maximalLevelZeroLabelMap (F := F) hN

end Langlands.BushnellKutzko
