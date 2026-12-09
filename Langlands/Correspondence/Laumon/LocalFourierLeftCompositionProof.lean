import Langlands.Correspondence.Laumon.LocalFourierExchangedDoubleTransformProof
import Langlands.Correspondence.Laumon.LocalFourierLeftCompositionChartReduction
import Langlands.Correspondence.Laumon.LocalFourierFiniteTargetPhaseLiftProof
import Langlands.Correspondence.Laumon.ArithmeticFourierInversionProof

/-!
# Left composition with the inverse transform

Proof of `LocalFourierLeftCompositionStatement` (Laumon (1987), (2.5.6)): the implication
`localFourierLeftCompositionChartReduction` of
`Langlands.Correspondence.Laumon.LocalFourierLeftCompositionChartReduction` applied to
`localFourierConcentration`, `localFourierOriginPhaseLift` (module
`Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLiftProof`, used at the universes
`u, u + 2, u + 1`), `localFourierFiniteTargetPhaseLift` and `arithmeticFourierInversion`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Left composition with the inverse transform** (Laumon (1987), (2.5.6)): for a nontrivial
`ψ` and every compatible system `S`, `F^(0,∞')` and the exchanged transform `F^(∞',0)` have lisse
lifts `F` and `G` on all arithmetic lisse inputs, and `a^* G(F(V))(1) ≅ V` naturally in `V`
(`LocalFourierLeftCompositionStatement`); from `localFourierLeftCompositionChartReduction` and the
proofs of its premises. -/
theorem localFourierLeftComposition : LocalFourierLeftCompositionStatement.{u} :=
  localFourierLeftCompositionChartReduction localFourierConcentration
    localFourierOriginPhaseLift localFourierFiniteTargetPhaseLift arithmeticFourierInversion

end Langlands.Henniart.Laumon
