import Langlands.Global.Arithmetic.HenniartGlobalizationReduction
import Langlands.ClassFieldTheory.Local.CommonClosureExistenceProof
import Langlands.VirtualRepresentation.Global.RelativeWeilLocalRestrictionProof
import Langlands.Automorphic.AssociatedCentralCharacterProof
import Langlands.Automorphic.AssociatedSupercuspidalInductionProof
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilTransferProof

/-!
# Henniart's relative globalization from Harris's Proposition 4.8

Henniart (2000), Sections 3.3–3.7: Harris (1998), Proposition 4.8 implies the relative
form of Théorème 3.1. The theorem `henniartGlobalization` proves
`HenniartGlobalizationStatement` at all four of its universe parameters, with no
hypotheses, by supplying the five local antecedents of
`HenniartGlobalizationReductionStatement` with their Library proofs.
-/

noncomputable section

set_option autoImplicit false

universe uK uQ uW uP

namespace Langlands.Global

/-- Henniart (2000), Sections 3.3–3.7: Harris (1998), Proposition 4.8 implies the
relative form of Théorème 3.1, `RelativeGaloisGlobalization`. The reduction
`henniartGlobalization_reduction` is applied to the proofs of normalized local reciprocity
families, Tate's local restriction formula for induced representations, the central
character comparison, the associated supercuspidal induction and local transfer
reciprocity. -/
theorem henniartGlobalization : HenniartGlobalizationStatement.{uK, uQ, uW, uP} :=
  henniartGlobalization_reduction
    LocalClassField.commonClosureReciprocityExistence
    ClassFieldTheory.Global.RelativeWeilGroup.localInducedRestriction
    ClassFieldTheory.Global.RelativeWeilGroup.associatedCentralCharacter
    ClassFieldTheory.Global.RelativeWeilGroup.associatedSupercuspidalInduction
    ClassFieldTheory.Global.RelativeWeilGroup.localTransferReciprocity

end Langlands.Global
