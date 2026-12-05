import Langlands.Global.Arithmetic.HenniartGlobalizationExactStabilizerProof
import Langlands.ClassFieldTheory.Local.CommonClosureExistenceProof
import Langlands.VirtualRepresentation.Global.RelativeWeilLocalRestrictionProof
import Langlands.Automorphic.AssociatedCentralCharacterProof
import Langlands.Automorphic.AssociatedSupercuspidalInductionProof
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilTransferProof

/-!
# Henniart's relative globalization from the exact-stabilizer Proposition 4.8

Henniart (2000), Théorème 3.1 and Sections 3.3–3.7, in the relative form
`RelativeGaloisGlobalization`, with Harris (1998), Proposition 4.8 taken in its
exact-stabilizer form `Harris.Proposition48ExactStabilizerStatement`. The reduction
`henniartGlobalizationExactStabilizerReduction` derives this implication from five
local statements; each of them is proved in the Library, and this file applies the
reduction to those five proofs.
-/

set_option autoImplicit false

universe uK uQ uW uP

namespace Langlands.Global

open Langlands.ClassFieldTheory.Global.RelativeWeilGroup

/-- Henniart (2000), Sections 3.3–3.7, with Harris (1998), Proposition 4.8 in its
exact-stabilizer form: `Harris.Proposition48ExactStabilizerStatement` implies the
relative form `RelativeGaloisGlobalization` of Théorème 3.1, at independent universes
`uK`, `uQ`, `uW` and `uP`. The reduction `henniartGlobalizationExactStabilizerReduction`
is applied to the proofs of its five local premises: the existence of normalized local
reciprocity families, Tate's restriction formula for induced reciprocity
representations, the central character comparison, the associated supercuspidal
induction and local transfer reciprocity. -/
theorem henniartGlobalizationExactStabilizer :
    HenniartGlobalizationExactStabilizerStatement.{uK, uQ, uW, uP} :=
  henniartGlobalizationExactStabilizerReduction
    LocalClassField.commonClosureReciprocityExistence
    localInducedRestriction
    associatedCentralCharacter
    associatedSupercuspidalInduction
    localTransferReciprocity

end Langlands.Global
