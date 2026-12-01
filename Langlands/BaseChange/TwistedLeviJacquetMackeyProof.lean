import Langlands.BaseChange.TwistedLeviJacquetMackeyReduction
import Langlands.BaseChange.TwistedLeviAssociatedInductionProof

/-!
# Proof of the Mackey relations on the proper twisted induction span of a Levi product

For the Levi products `∏ᵢ GL_{Bᵢ}(E)` of `GL_n(E)` over a cyclic extension `E/F` of a
characteristic-zero nonarchimedean local field, with the entrywise action of `σ`, the theorem
`twistedLeviJacquetMackey` proves `TwistedLeviJacquetMackeyStatement`, the Mackey relations of
Rogawski (1988), Lemma 8.2 and §9: the descent operators `x ↦ x ∘ₗ (L C ∘ₗ CT C)` preserve the
proper twisted induction span, act on each induced piece by a scalar modulo the pieces with
strictly more blocks, with a nonzero diagonal scalar, and their products lie in their linear
span.

The proof applies `twistedLeviJacquetMackeyReduction`, the implication from the associated-Levi
trace identity `TwistedLeviAssociatedInductionStatement` at the carrier universes `z` and
`max v z` to the Mackey relations at carrier universe `z`, to the two universe instances of
`twistedLeviAssociatedInduction`. See the paired Markdown.
-/

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

/-- Rogawski (1988), Lemma 8.2 and §9: the Mackey relations of the descent operators on the
proper twisted induction span of a Levi product of `GL_n(E)`, with independent field universe
`u`, extension universe `v` and carrier universe `z`. The associated-Levi trace identity is used
for coefficients in `Type z` and in `Type (max v z)`, the universe of the function model of a
relative induced representation. -/
theorem twistedLeviJacquetMackey.{u, v, z} : TwistedLeviJacquetMackeyStatement.{u, v, z} :=
  twistedLeviJacquetMackeyReduction.{u, v, z} twistedLeviAssociatedInduction.{u, v, z}
    twistedLeviAssociatedInduction.{u, v, max v z}

end Langlands.BaseChange.TwistedLeviPaleyWiener
