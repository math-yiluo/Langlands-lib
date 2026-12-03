import Langlands.AbelianScheme.ConnectedMultiplicationPreimageCurveReduction
import Langlands.AlgebraicGeometry.Picard.InfiniteFieldBertiniSmoothSectionProof
import Langlands.AlgebraicGeometry.Picard.AmpleDivisorGeometricallyConnectedProof

/-! # Curves with geometrically connected preimages under multiplication

This module proves `Langlands.AbelianScheme.ConnectedMultiplicationPreimageCurveStatement`
(Milne, *Jacobian varieties*, proof of Theorem 10.1) by applying the reduction
`connectedMultiplicationPreimageCurve_of_bertini_of_ampleDivisorConnected` to Bertini's
theorem over an infinite field
(`Langlands.AlgebraicGeometry.Picard.infiniteFieldBertiniSmoothSection`) and to the geometric
connectedness of the support of an effective ample divisor
(`Langlands.AlgebraicGeometry.Picard.ampleDivisorGeometricallyConnected`). -/

universe u

namespace Langlands.AbelianScheme

/-- An abelian variety `A` over an infinite field `k` receives a `k`-morphism `i : C ⟶ A` from
a smooth proper geometrically connected curve `C` such that, for every `n` with `(n : k) ≠ 0`,
the preimage of `C` under multiplication by `n` is geometrically connected over `k`. -/
theorem connectedMultiplicationPreimageCurve :
    ConnectedMultiplicationPreimageCurveStatement.{u} :=
  connectedMultiplicationPreimageCurve_of_bertini_of_ampleDivisorConnected
    Langlands.AlgebraicGeometry.Picard.infiniteFieldBertiniSmoothSection
    Langlands.AlgebraicGeometry.Picard.ampleDivisorGeometricallyConnected

end Langlands.AbelianScheme
