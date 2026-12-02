import Langlands.AbelianScheme.CurveHilbertDifferenceSumReduction
import Langlands.AbelianScheme.CurveHilbertSymmetricDescentProof

/-! # Difference sum maps on Hilbert schemes of points of a curve -/

universe u

namespace Langlands.AbelianScheme

/-- The product of the pairwise values of a morphism to an abelian scheme descends
to the product of two Hilbert schemes of the curve. -/
theorem curveHilbertDifferenceSum : CurveHilbertDifferenceSumStatement.{u} :=
  curveHilbertDifferenceSum_of_symmetricDescent curveHilbertSymmetricDescent

end Langlands.AbelianScheme
