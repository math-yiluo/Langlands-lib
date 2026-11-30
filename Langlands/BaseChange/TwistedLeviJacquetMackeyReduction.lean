import Langlands.BaseChange.TwistedLeviMackeyRelations

/-!
# The Mackey relations on Levi products: reduction to associated induction

For the Levi products `∏ᵢ GL_{Bᵢ}(E)` of `GL_n(E)` over a cyclic extension `E/F` of a
characteristic-zero nonarchimedean local field, with the entrywise action of `σ`, the
proposition `TwistedLeviJacquetMackeyReductionStatement` is the implication from
`TwistedLeviAssociatedInductionStatement`, the equality of the twisted traces of normalized
induction from Weyl-associated refinements (Bernstein–Deligne–Kazhdan (1986), §5.4,
Lemma (iii), in the twisted setting of Rogawski (1988), Lemma 8.2), to
`TwistedLeviJacquetMackeyStatement`, the Mackey relations of Rogawski (1988), Lemma 8.2 and §9.
The hypothesis is taken at two carrier universes: that of the coefficients and that of the
relative induced function model. The theorem `twistedLeviJacquetMackeyReduction` proves the
implication; it does not prove the hypothesis. See the paired Markdown.
-/

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

/-- The Mackey relations of the descent operators on the proper twisted induction span of a
Levi product follow from the equality of twisted traces of normalized induction from
Weyl-associated refinements. With field universe `u'`, extension universe `v'` and carrier
universe `z'` in the conclusion, the hypothesis is used for coefficients in `Type z'` and for
coefficients in `Type (max v' z')`, the universe of the functions on the Levi product that
carry a relative induced representation. This is the derivation of Rogawski (1988), Lemma 8.2,
from the geometric lemma and the associated-Levi identity of Bernstein–Deligne–Kazhdan (1986),
§5.4, Lemma (iii). -/
def TwistedLeviJacquetMackeyReductionStatement.{u', v', z'} : Prop :=
  TwistedLeviAssociatedInductionStatement.{u', v', z'} →
    TwistedLeviAssociatedInductionStatement.{u', v', max v' z'} →
      TwistedLeviJacquetMackeyStatement.{u', v', z'}

/-- Proof of `TwistedLeviJacquetMackeyReductionStatement`. The geometric lemma on the Levi
product, with its σ-stable support filtration, and the two association hypotheses expand every
relative induced distribution precomposed with a descent test map `L C ∘ CT C`, for every
proper refinement `C`, as a sum of induced traces of relative Jacquet modules; the scalar
action modulo finer pieces, the nonzero diagonal scalars and the closure under composition are
read off from these expansions. -/
theorem twistedLeviJacquetMackeyReduction.{u', v', z'} :
    TwistedLeviJacquetMackeyReductionStatement.{u', v', z'} :=
  twistedLeviJacquetMackey_of_associatedInduction

end Langlands.BaseChange.TwistedLeviPaleyWiener
