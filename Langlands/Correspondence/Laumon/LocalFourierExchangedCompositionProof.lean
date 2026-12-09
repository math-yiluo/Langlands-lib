import Langlands.Correspondence.Laumon.LocalFourierLeftCompositionProof
import Langlands.Correspondence.Laumon.LocalFourierExchangedCompositionReduction
import Langlands.Correspondence.Laumon.InversionTargetInfinityRestrictionProof

/-!
# Exchanged composition with the inverse transform

Proof of `LocalFourierExchangedCompositionStatement` (Laumon (1987), (2.5.6)): the implication
`localFourierExchangedCompositionReduction` of
`Langlands.Correspondence.Laumon.LocalFourierExchangedCompositionReduction` applied to
`localFourierConcentration`, `arithmeticFourierInversion`, `inversionTargetInfinityRestriction`
and `localFourierExchangedDoubleTransform` (module
`Langlands.Correspondence.Laumon.LocalFourierExchangedDoubleTransformProof`).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Exchanged composition with the inverse transform** (Laumon (1987), (2.5.6)): for a
nontrivial `ψ` and every compatible system `S`, `F^(0,∞')` has a lisse lift `F` on all arithmetic
lisse inputs, `F^(∞',0)` has a lisse lift `G` on the inputs at the dual infinity with all slopes
`< 1`, and `a'^* F(G(W))(1) ≅ W` naturally in such `W`
(`LocalFourierExchangedCompositionStatement`); from `localFourierExchangedCompositionReduction`
and the proofs of its premises. -/
theorem localFourierExchangedComposition : LocalFourierExchangedCompositionStatement.{u} :=
  localFourierExchangedCompositionReduction localFourierConcentration arithmeticFourierInversion
    inversionTargetInfinityRestriction localFourierExchangedDoubleTransform

end Langlands.Henniart.Laumon
