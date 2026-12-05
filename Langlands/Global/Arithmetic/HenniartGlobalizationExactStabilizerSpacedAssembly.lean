import Langlands.Global.Arithmetic.HenniartGlobalizationExactStabilizerSpacedProof
import Langlands.ClassFieldTheory.Local.CommonClosureExistenceProof
import Langlands.VirtualRepresentation.Global.RelativeWeilLocalRestrictionProof
import Langlands.Automorphic.AssociatedCentralCharacterProof
import Langlands.Automorphic.AssociatedSupercuspidalInductionProof
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilTransferProof

/-! # Relative globalization from the spaced exact-stabilizer proposition

The five local premises of `HenniartGlobalizationExactStabilizerSpacedReductionStatement`
are theorems of the Library; applying the reduction to them proves
`HenniartGlobalizationExactStabilizerSpacedStatement` with no further hypotheses. -/

set_option autoImplicit false

universe uK uQ uW uP

namespace Langlands.Global

/-- Henniart's relative globalization from the spaced exact-stabilizer Proposition 4.8:
the reduction `henniartGlobalizationExactStabilizerSpacedReduction` applied to the
Library's proofs of normalized local reciprocity, restriction of induced Weil
representations, associated central characters, associated supercuspidal induction and
local transfer reciprocity. -/
theorem henniartGlobalizationExactStabilizerSpaced :
    HenniartGlobalizationExactStabilizerSpacedStatement.{uK, uQ, uW, uP} :=
  henniartGlobalizationExactStabilizerSpacedReduction
    Langlands.LocalClassField.commonClosureReciprocityExistence
    Langlands.ClassFieldTheory.Global.RelativeWeilGroup.localInducedRestriction
    Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedCentralCharacter
    Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedSupercuspidalInduction
    Langlands.ClassFieldTheory.Global.RelativeWeilGroup.localTransferReciprocity

end Langlands.Global
