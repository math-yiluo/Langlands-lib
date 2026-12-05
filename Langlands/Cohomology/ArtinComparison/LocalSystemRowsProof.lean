import Langlands.Cohomology.ArtinComparison.ElementaryFibrationLocalTriviality
import Langlands.Cohomology.ArtinComparison.LocalSystemRowsReduction
import Langlands.Cohomology.ArtinComparison.PuncturedCurveCohomologyProof

/-! # Classical cohomology rows of elementary fibrations -/

namespace Langlands.Cohomology.ArtinComparison

/-- For an elementary fibration over a smooth affine complex base, the ordinary
higher direct images of a finite constant sheaf on complex points vanish in degrees
at least two and are finite locally constant in degrees zero and one. -/
theorem artinElementaryFibrationLocalSystemRows :
    ArtinElementaryFibrationLocalSystemRowsStatement :=
  artinElementaryFibrationLocalSystemRowsReduction
    elementaryFibrationLocalTriviality puncturedCurveCohomology

end Langlands.Cohomology.ArtinComparison
