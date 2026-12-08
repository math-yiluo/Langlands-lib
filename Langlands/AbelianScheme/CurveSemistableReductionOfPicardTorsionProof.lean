import Langlands.AbelianScheme.CurveSemistableReductionOfPicardTorsionReduction
import Langlands.AbelianScheme.MinimalRegularModelExistence.Proof
import Langlands.AbelianScheme.MinimalRegularModelSemistableOfPicardTorsionProof
import Langlands.AbelianScheme.PointedGenusZeroSemistableModelProof

/-! # Semistable reduction of pointed curves with full `ℓ`-torsion in the Picard group -/

universe u

namespace Langlands.AbelianScheme

/-- A smooth proper geometrically connected curve over the fraction field of a discrete
valuation ring, with a rational point and full `ℓ`-torsion in its Picard group for a prime
`ℓ > 768 g` nonzero in the residue field, is the generic fibre of a semistable curve over
the ring with normal stalks (Stacks Project, *Semistable Reduction*, Sections 15–17, after
Artin and Winters). The proof applies `curveSemistableReductionOfPicardTorsionReduction` to
the existence of minimal regular models, the genus zero case and the semistability of
minimal regular models in positive genus. -/
theorem curveSemistableReductionOfPicardTorsion :
    CurveSemistableReductionOfPicardTorsionStatement.{u} :=
  curveSemistableReductionOfPicardTorsionReduction minimalRegularModelExistence
    pointedGenusZeroSemistableModel minimalRegularModelSemistableOfPicardTorsion

end Langlands.AbelianScheme
