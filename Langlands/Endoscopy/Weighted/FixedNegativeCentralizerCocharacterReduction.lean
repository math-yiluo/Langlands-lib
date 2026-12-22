import Langlands.Endoscopy.Weighted.AssociatedCocharacterData
import Langlands.Endoscopy.Weighted.AmbientBracketSurjectivity
import Langlands.Endoscopy.Weighted.FixedNegativeCentralizerCocharacter

/-!
# Descent of associated cocharacters to the connected fixed group

This file states that `FixedNegativeCentralizerCocharacterStatement` follows from
`AssociatedCocharacterDataStatement` and `AmbientBracketSurjectivityStatement`. It states the
implication and does not prove it.
-/

universe u

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

/-- **Descent to a rational cocharacter of the connected fixed group.** If every nilpotent
element over a finite field has a cocharacter over a separable closure with the properties of
`IsAssociatedCocharacterData` (`AssociatedCocharacterDataStatement`), and `ad X` maps weight `i`
onto weight `i + 2` for `i ≥ 1` whenever `X` has weight `2` and no negative centralizer
(`AmbientBracketSurjectivityStatement`), then a nilpotent element of a grade of a tame action
of `μ_m` has a rational cocharacter of the connected fixed group for which it has weight `2`
and no negative centralizer (`FixedNegativeCentralizerCocharacterStatement`). -/
def FixedNegativeCentralizerCocharacterReductionStatement : Prop :=
  AssociatedCocharacterDataStatement.{u} → AmbientBracketSurjectivityStatement.{u} →
    FixedNegativeCentralizerCocharacterStatement.{u}

end Langlands.Endoscopy.Weighted.GradedNilpotent
