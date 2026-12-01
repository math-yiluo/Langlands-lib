import Langlands.BaseChange.TwistedLeviJacquetDescentAssembly
import Langlands.BaseChange.TwistedLeviJacquetTraceRealizationReduction
import Langlands.BaseChange.TwistedJacquetTraceRealizationProof
import Langlands.BaseChange.TwistedLeviJacquetMackeyProof

/-!
# Proof of the Jacquet descent identity for proper twisted inductions on Levi products

For the Levi products `∏ᵢ GL_{Bᵢ}(E)` of `GL_n(E)` over a cyclic extension `E/F` of a
characteristic-zero nonarchimedean local field, with the entrywise action of `σ`, the theorem
`twistedLeviJacquetDescent` proves `TwistedLeviJacquetDescentStatement`: given test maps `CT C`
realizing twisted induction from the proper refinements `C` of a block shape `B`, there are lift
maps `L C` sending irreducible twisted characters of the Levi product of `B` into the span of
those of `C`, and coefficients `c`, with `x = ∑_C c C • (x ∘ₗ (L C ∘ₗ CT C))` for every `x` in
the proper twisted induction span. This is Rogawski (1988), Proposition 7.1, Lemma 8.2 and
Proposition 9.1, following Bernstein–Deligne–Kazhdan (1986), §5.5.

The proof applies `twistedLeviJacquetDescent_of_prerequisites` to the relative trace realization
`twistedLeviJacquetTraceRealizationReduction twistedJacquetTraceRealization` and to the Mackey
relations `twistedLeviJacquetMackey`. See the paired Markdown.
-/

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

/-- Rogawski (1988), Proposition 7.1, Lemma 8.2 and Proposition 9.1: the Jacquet descent identity
for proper twisted inductions on the Levi products of `GL_n(E)`, with independent field universe
`u'`, extension universe `v'` and carrier universe `z'`. The relative trace realization comes from
single-`GL_n` realization through the fine-Levi reduction; the Mackey relations come from the
associated-Levi trace identity. -/
theorem twistedLeviJacquetDescent.{u', v', z'} :
    TwistedLeviJacquetDescentStatement.{u', v', z'} :=
  twistedLeviJacquetDescent_of_prerequisites
    (twistedLeviJacquetTraceRealizationReduction.{u', v', z'}
      twistedJacquetTraceRealization.{u', v', z'})
    twistedLeviJacquetMackey.{u', v', z'}

end Langlands.BaseChange.TwistedLeviPaleyWiener
