import Langlands.AbelianScheme.CurveAlbaneseExistenceReduction
import Langlands.AbelianScheme.CurveJacobianHomExtProof
import Langlands.AbelianScheme.CurveJacobianFactorizationProof

/-! # Existence of the Albanese pair of a smooth proper curve over a field -/

universe u

namespace Langlands.AbelianScheme

/-- Every smooth proper geometrically connected curve over a field has an Albanese pair: the
Jacobian pair `(J, F)`, with `F : C ×_k C ⟶ J` the map `(P₁, P₂) ↦ [P₁] - [P₂]` (Milne,
*Jacobian varieties*, Proposition 6.4 and Remark 6.5). -/
theorem curveAlbaneseExistenceStatement : CurveAlbaneseExistenceStatement.{u} :=
  curveAlbaneseExistence_of_curveJacobianStatements curveJacobianHomExtStatement
    curveJacobianFactorization

end Langlands.AbelianScheme
