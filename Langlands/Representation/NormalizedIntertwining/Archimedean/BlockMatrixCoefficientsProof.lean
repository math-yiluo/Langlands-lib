import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficientReductionProof
import Langlands.Representation.RealReductive.UnitaryGlobalizationProof
import Langlands.Representation.RealReductive.AnalyticMatrixCoefficientProof

/-!
# Proof of `BlockMatrixCoefficientStatement`

The matrix coefficients of the irreducible admissible blocks of `GL_n(ℝ)` and `GL_n(ℂ)` with
invariant positive forms. The reduction `blockMatrixCoefficientReduction` derives the statement
from Harish-Chandra's unitary globalization theorem
(`Langlands.RealReductive.unitaryGlobalization`) and the analyticity and determination of
`K`-finite, `Z(𝔤_ℂ)`-finite matrix coefficients
(`Langlands.RealReductive.analyticMatrixCoefficient`), both taken in universe `0`. See the
paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- **Matrix coefficients of the archimedean blocks.** `BlockMatrixCoefficientStatement`, from
the reduction `blockMatrixCoefficientReduction` applied to unitary globalization and to the
determination of `K`-finite, `Z(𝔤_ℂ)`-finite matrix coefficients. -/
theorem blockMatrixCoefficients : BlockMatrixCoefficientStatement :=
  blockMatrixCoefficientReduction Langlands.RealReductive.unitaryGlobalization.{0, 0, 0}
    Langlands.RealReductive.analyticMatrixCoefficient.{0, 0, 0, 0}

end Langlands.NormalizedIntertwining.Archimedean
