import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Representation.Geometric.BlockShapeCutCounts

/-! # The standard Levi shape for the full set of simple roots -/

namespace Langlands.KazhdanPatterson

/-- The standard shape of the set of all simple roots of `GL_r` has one block. -/
theorem kpRootShape_univ_length {r : ℕ} (hr : 0 < r) :
    (kpRootShape r Finset.univ).length = 1 := by
  have hc := (kpRootShape r Finset.univ).cuts_card
  rw [kpRootShape_cuts, Finset.compl_univ, Finset.card_empty] at hc
  rcases Nat.eq_zero_or_pos (kpRootShape r Finset.univ).length with h0 | h0
  · exfalso
    have hs := (kpRootShape r Finset.univ).sum_eq
    rw [Finset.sum_eq_zero (fun i _ => absurd i.isLt (by omega))] at hs
    omega
  · omega

end Langlands.KazhdanPatterson
