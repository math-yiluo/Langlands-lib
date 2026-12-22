import Langlands.Endoscopy.Weighted.AdjointUnipotentExpansion
import Langlands.Endoscopy.Weighted.FixedNegativeCentralizerCocharacterReduction

/-!
# Descent of associated cocharacters, given the adjoint expansion

This file states that `FixedNegativeCentralizerCocharacterReductionStatement` follows from
`AdjointUnipotentExpansionStatement`. It states the implication and does not prove it.
-/

universe u

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

/-- **Descent to the connected fixed group, given the adjoint expansion.** If the adjoint action
of the rational points of a dynamic unipotent subgroup `U_H(χ)` has the first-order expansion of
`AdjointUnipotentExpansionStatement`, then `FixedNegativeCentralizerCocharacterReductionStatement`
holds: the existence of associated cocharacter data over a separable closure
(`AssociatedCocharacterDataStatement`) and ambient bracket surjectivity
(`AmbientBracketSurjectivityStatement`) together imply that a nilpotent element of a grade of a
tame action of `μ_m` over a finite field has a rational cocharacter of the connected fixed group
for which it has weight `2` and no negative centralizer
(`FixedNegativeCentralizerCocharacterStatement`). -/
def AdjointExpansionReductionStatement : Prop :=
  AdjointUnipotentExpansionStatement.{u} → FixedNegativeCentralizerCocharacterReductionStatement.{u}

end Langlands.Endoscopy.Weighted.GradedNilpotent
