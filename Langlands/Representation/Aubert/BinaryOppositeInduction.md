# Opposite induction of a binary tensor

`Langlands.Aubert.ActualCutComplex.opposite_binary` identifies normalized
induction from the lower parabolic of `Shahidi.twoBlocks a b ha hb` of
`Derivative.binaryLeviTensor D ha hb A B` with the upper normalized
binary product of $B,A$ transported along $b+a=a+b$. Both ranks must be
positive. The two factors can be arbitrary smooth complex representations
over the given p-adic field. The conclusion is existence of an equivariant
linear isomorphism. `oppositeBinaryEquiv` selects one such isomorphism
by classical choice for each pair of factors.

The proof specializes `glOppositeProductReversal` to the indexed family
with entries $A,B$. That theorem conjugates the lower parabolic to the
upper parabolic for the reversed shape and reindexes the tensor factors.
On the two indices, the reversed shape has sizes $b,a$ and the reversed
family has entries $B,A$. Transporting the rank preserves the induced
object by equality elimination in `cast_product`. The last isomorphism
uses `binaryNormalizedProductTwoBlockIso` under `generalLinearRankCast`
to express the answer in the binary functor convention of
`TerminalProductStatement`.
