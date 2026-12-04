import Langlands.AbelianScheme.CurvePicardZeroAlbaneseReduction
import Langlands.AbelianScheme.CurveJacobianFactorizationProof

/-! # The Albanese variety of a curve is isomorphic to `Pic⁰` -/

universe u

namespace Langlands.AbelianScheme

/-- **The Albanese variety of a curve is `Pic⁰`** (Milne, *Jacobian varieties*, Proposition 6.4
and Remark 6.5). For a smooth proper geometrically connected curve over a field, the abelian
variety of an Albanese pair is isomorphic, as a commutative group scheme, to the identity
component of the Picard scheme. The proof applies `curvePicardZeroAlbaneseReduction`, which
derives this from the factorization of diagonal-vanishing maps through the Jacobian, to
`curveJacobianFactorization`, which proves that factorization. -/
theorem curvePicardZeroAlbanese : CurvePicardZeroAlbaneseStatement.{u} :=
  curvePicardZeroAlbaneseReduction curveJacobianFactorization

end Langlands.AbelianScheme
