import Langlands.AbelianScheme.CurveJacobianFactorizationReduction
import Langlands.AbelianScheme.CurveHilbertDifferenceSumProof
import Langlands.AbelianScheme.CurveHilbertLinearEquivalenceProof
import Langlands.AbelianScheme.CurveAbelDifferenceQuotientProof

/-! # Factorization of diagonal-vanishing maps through the Jacobian -/

universe u

namespace Langlands.AbelianScheme

/-- Every morphism over `k` from `C ×_k C` to an abelian scheme that vanishes on the diagonal
factors through the Jacobian difference map by a homomorphism of abelian schemes. -/
theorem curveJacobianFactorization : CurveJacobianFactorizationStatement.{u} :=
  curveJacobianFactorizationReduction curveHilbertDifferenceSum curveHilbertLinearEquivalence
    curveAbelDifferenceQuotientStatement

end Langlands.AbelianScheme
