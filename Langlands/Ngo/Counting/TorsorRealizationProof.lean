import Langlands.Ngo.Counting.TorsorDescentProof
import Langlands.Ngo.Counting.TorsorRealization.Labels
import Langlands.Ngo.Counting.TorsorRealization.Matching

/-! # Effective descent of twisted points and their arrows -/

namespace Langlands.Ngo.Counting

universe u

/-- Realize the prescribed geometric point and twist, and identify arrows
by their labels relative to the chosen geometric sections. -/
theorem torsorRealization : TorsorRealizationStatement.{u} := by
  intro k _ _ G _ _ X _ a
  constructor
  · exact fun m z => Realization.realize_geometric (G := G) (a := a) m z
  · intro A B x y
    exact Realization.labels A B x y (Realization.matching A B torsorDescent x)

end Langlands.Ngo.Counting
