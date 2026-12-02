import Langlands.AbelianScheme.CurveHilbertLinearEquivalenceReduction
import Langlands.AbelianScheme.ProjectiveLineAbelianConstant

/-! # Morphisms from Hilbert schemes of a curve to abelian varieties are constant on linear
systems -/

universe u

namespace Langlands.AbelianScheme

/-- **Morphisms to abelian varieties are constant on linear systems**: the pencil reduction to
the projective line, combined with the constancy of morphisms from `ℙ¹` to an abelian
variety. -/
theorem curveHilbertLinearEquivalence : CurveHilbertLinearEquivalenceStatement.{u} :=
  CurveHilbertPencil.curveHilbertLinearEquivalence_of_projectiveLineAbelianConstant
    projectiveLineAbelianConstant

end Langlands.AbelianScheme
