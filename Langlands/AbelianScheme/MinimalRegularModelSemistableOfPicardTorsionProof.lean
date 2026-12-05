import Langlands.AbelianScheme.RegularModel.ArtinWintersReduction
import Langlands.AbelianScheme.RegularModel.ClosedFibreGenusBoundsProof
import Langlands.AbelianScheme.RegularModel.CurvePicardGeometricEqualityProof
import Langlands.AbelianScheme.RegularModel.NumericalDataProof
import Langlands.AbelianScheme.RegularModel.NumericalTypeEntryBoundProof
import Langlands.AbelianScheme.RegularModel.NumericalTypePicardGraphBound
import Langlands.AbelianScheme.RegularModel.PicardTorsionSequenceProof
import Langlands.AbelianScheme.RegularModel.PicardTorsionSpecializationProof

/-! # Semistability of a pointed minimal regular model with full Picard torsion -/

universe u

namespace Langlands.AbelianScheme

/-- Artin–Winters semistable reduction: a minimal regular model of a pointed smooth proper
curve of positive genus `g` whose Picard group contains `(ℤ/ℓℤ)^{2g}`, for a prime
`ℓ > 768 g` that is nonzero in the residue field, is a semistable curve. -/
theorem minimalRegularModelSemistableOfPicardTorsion :
    MinimalRegularModelSemistableOfPicardTorsionStatement.{u} :=
  regularModelArtinWintersReduction numericalTypeEntryBound numericalTypePicardGraphBound
    regularModelNumericalData regularModelPicardTorsionSequence
    regularModelPicardTorsionSpecialization regularModelClosedFibreGenusBounds
    curvePicardTorsionBound curvePicardGeometricEquality

end Langlands.AbelianScheme
