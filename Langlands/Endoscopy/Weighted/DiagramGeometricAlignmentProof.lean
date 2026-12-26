import Langlands.Endoscopy.Weighted.DiagramGeometricAlignment
import Langlands.Endoscopy.Weighted.DiagramPinnedDescentProof
import Langlands.Endoscopy.Weighted.DiagramUnramifiedCoordinatesProof
import Langlands.Endoscopy.Weighted.DiagramUnramifiedDifferentialProof
import Langlands.Endoscopy.Weighted.DiagramUnramifiedSplittingProof

/-! # Rational realization of the geometric centralizer comparisons: proof -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

universe v

namespace DiagramGeometricAlignment

/-- The rational realization follows from pinned descent, the cocharacter
comparison, the inverse differential and its realization in all charts. -/
theorem of_statements (descent : DiagramPinnedDescentStatement.{0})
    (coordinates : DiagramUnramifiedCoordinatesStatement.{v})
    (differential : DiagramUnramifiedDifferentialStatement.{v})
    (splitting : DiagramUnramifiedSplittingStatement.{v}) :
    DiagramGeometricAlignmentStatement.{v} := by
  intro F _ _ _ _ _ D Z X B O ε Q m a h b g p n L C I S push A hm hn twist projection hs
  obtain ⟨P⟩ := coordinates Q C
  obtain ⟨R⟩ := differential P
  obtain ⟨U, hU⟩ := A.realize descent hm hn twist projection hs
  exact ⟨P, R, U, (splitting R twist projection).2 U, hU⟩

end DiagramGeometricAlignment

/-- Geometric centralizer comparisons are realized rationally in charts
which realize the inverse differential. -/
theorem diagramGeometricAlignment : DiagramGeometricAlignmentStatement.{v} :=
  DiagramGeometricAlignment.of_statements diagramPinnedDescent diagramUnramifiedCoordinates
    diagramUnramifiedDifferential diagramUnramifiedSplitting

end Langlands.Endoscopy.Weighted
