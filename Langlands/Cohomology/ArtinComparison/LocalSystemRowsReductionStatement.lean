import Langlands.Cohomology.ArtinComparison.ElementaryFibrationTopology
import Langlands.Cohomology.ArtinComparison.LocalSystemRows

/-!
# Reduction of the cohomology rows of elementary fibrations to topological inputs

`ArtinElementaryFibrationLocalSystemRowsReductionStatement`: local triviality of elementary
fibrations on complex points (`ElementaryFibrationLocalTrivialityStatement`) and the cohomology
of punctured curves (`PuncturedCurveCohomologyStatement`) imply the classical cohomology rows
of elementary fibrations over smooth affine complex bases
(`ArtinElementaryFibrationLocalSystemRowsStatement`).
-/

namespace Langlands.Cohomology.ArtinComparison

/-- **Reduction of the cohomology rows of elementary fibrations.** If elementary fibrations
over smooth complex bases are locally trivial on complex points, and the complex points of a
smooth connected non-complete curve have constant-coefficient cohomology vanishing above degree
one and finite in degrees zero and one, then for every elementary fibration over a smooth affine
complex base and every finite constant coefficient module the higher direct images vanish above
degree one and are finite locally constant in degrees zero and one. -/
def ArtinElementaryFibrationLocalSystemRowsReductionStatement : Prop :=
  ElementaryFibrationLocalTrivialityStatement → PuncturedCurveCohomologyStatement →
    ArtinElementaryFibrationLocalSystemRowsStatement

end Langlands.Cohomology.ArtinComparison
