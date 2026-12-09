import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficients
import Langlands.Representation.RealReductive.UnitaryGlobalizationStatement
import Langlands.Representation.RealReductive.AnalyticMatrixCoefficientStatement

/-!
# Reduction of the block matrix coefficients to unitary globalization and analyticity

`BlockMatrixCoefficientReductionStatement` says that Harish-Chandra's unitary globalization
theorem (`Langlands.RealReductive.UnitaryGlobalizationStatement`) and the analyticity and
determination of `K`-finite, `Z(𝔤_ℂ)`-finite matrix coefficients
(`Langlands.RealReductive.AnalyticMatrixCoefficientStatement`) imply
`BlockMatrixCoefficientStatement`, the matrix coefficients of the irreducible admissible blocks
of `GL_n(ℝ)` and `GL_n(ℂ)` with invariant positive forms. The two general statements are taken
at the universes of the general linear groups, the type `Langlands.GeneralLinear n F` and the
spaces of `K`-finite functions all living in `Type`. The module states the implication and
proves nothing. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- Unitary globalization and the determination of `K`-finite, `Z(𝔤_ℂ)`-finite matrix
coefficients, at the universes of the general linear groups, imply the matrix coefficients of
the blocks (`BlockMatrixCoefficientStatement`). -/
def BlockMatrixCoefficientReductionStatement : Prop :=
  Langlands.RealReductive.UnitaryGlobalizationStatement.{0, 0, 0} →
    Langlands.RealReductive.AnalyticMatrixCoefficientStatement.{0, 0, 0, 0} →
      BlockMatrixCoefficientStatement

end Langlands.NormalizedIntertwining.Archimedean
