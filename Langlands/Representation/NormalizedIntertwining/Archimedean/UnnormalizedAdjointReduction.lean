import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficients

/-!
# Reduction of the archimedean unnormalized adjoint identity to block matrix coefficients

`UnnormalizedAdjointReductionStatement` says that `BlockMatrixCoefficientStatement`, the matrix
coefficients of the irreducible admissible blocks of `GL_n(ℝ)` and `GL_n(ℂ)` with invariant
positive forms, implies `UnnormalizedAdjointStatement`, the adjoint identity of the
unnormalized intertwining integrals of `GL_N(ℝ)` and `GL_N(ℂ)` on a cone. The module states the
implication and proves nothing. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- The matrix coefficients of the blocks (`BlockMatrixCoefficientStatement`) imply the adjoint
identity of the archimedean unnormalized intertwining integrals (`UnnormalizedAdjointStatement`). -/
def UnnormalizedAdjointReductionStatement : Prop :=
  BlockMatrixCoefficientStatement → UnnormalizedAdjointStatement

end Langlands.NormalizedIntertwining.Archimedean
