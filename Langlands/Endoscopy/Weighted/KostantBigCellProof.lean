import Langlands.Endoscopy.Weighted.KostantBigCell
import Langlands.Endoscopy.Weighted.KostantElimination
import Langlands.Endoscopy.Weighted.KostantLiftUnique

/-! # Normalized transport from the regular Cartan to the Kostant slice -/

universe u

namespace Langlands.Endoscopy.Weighted

/-- The two unipotent conjugations give the unique normalized lift. -/
theorem kostantBigCell : KostantBigCellStatement.{u} := by
  intro k _ G _ p hc z
  exact kostantBigCell_of_lifts k G p hc z
    (KostantElimination.negative p hc z) (KostantElimination.positive p hc z)

end Langlands.Endoscopy.Weighted
