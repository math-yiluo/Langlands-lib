import Langlands.AbelianScheme.ConnectedMultiplicationPreimageCurveProof
import Langlands.AbelianScheme.ConnectedMultiplicationPreimageGenerationProof
import Langlands.AbelianScheme.CurveAlbaneseExistenceReduction
import Langlands.AbelianScheme.CurveJacobianFactorizationProof
import Langlands.AbelianScheme.CurveJacobianHomExtProof
import Langlands.AbelianScheme.JacobianQuotientReduction

/-! # Abelian varieties over infinite fields are quotients of Jacobians -/

universe u

namespace Langlands.AbelianScheme

/-- Every abelian variety over an infinite field is a quotient of the Jacobian of a smooth
proper geometrically connected curve (Milne, *Jacobian varieties*, Theorem 10.1). -/
theorem jacobianQuotient : JacobianQuotientStatement.{u} :=
  jacobianQuotient_of_curveStatements
    (curveAlbaneseExistence_of_curveJacobianStatements curveJacobianHomExtStatement
      curveJacobianFactorization)
    connectedMultiplicationPreimageCurve connectedMultiplicationPreimageGeneration

end Langlands.AbelianScheme
