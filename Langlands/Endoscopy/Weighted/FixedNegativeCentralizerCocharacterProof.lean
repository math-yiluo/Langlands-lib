import Langlands.Endoscopy.Weighted.AdjointExpansionReductionProof
import Langlands.Endoscopy.Weighted.AdjointUnipotentExpansionProof
import Langlands.Endoscopy.Weighted.AssociatedCocharacterDataProof
import Langlands.Endoscopy.Weighted.AmbientBracketDuality

/-!
# A rational cocharacter of the connected fixed group with no negative centralizer

This file proves `FixedNegativeCentralizerCocharacterStatement` by combining four theorems of
the Library: the descent `adjointExpansionReduction`, the adjoint expansion
`adjointUnipotentExpansionStatement`, the existence of associated cocharacter data
`associatedCocharacterData`, and the bracket surjectivity `ambientBracketSurjectivity`.
-/

universe u

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

/-- **A rational cocharacter of the connected fixed group with no negative centralizer.** A
nilpotent element `X` of a grade of a tame action of `μ_m` on a connected reductive group over a
finite field has a cocharacter `χ` of the identity component of the fixed group, defined over the
field, for which `X` has weight `2` and no nonzero vector of negative weight centralizes `X`. -/
theorem fixedNegativeCentralizerCocharacter :
    FixedNegativeCentralizerCocharacterStatement.{u} :=
  adjointExpansionReduction adjointUnipotentExpansionStatement associatedCocharacterData
    ambientBracketSurjectivity

end Langlands.Endoscopy.Weighted.GradedNilpotent
