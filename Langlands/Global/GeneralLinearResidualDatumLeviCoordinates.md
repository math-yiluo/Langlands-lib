# Block coordinates of a permutation integral

`datumLeviFamily` fixes all but one block in a product of adelic general
linear groups and transports the resulting tuple to the standard scheme
Levi by `blockLeviAdelicEquiv` in the inverse direction. Continuity follows
from continuity of the update operation and of the inverse equivalence.

`leviPointsHom_datumBlockConjugation` identifies target block $i$ with
source block $w^{-1}i$ after the Weyl conjugation. The proof applies the
adelic form of the conjugacy equation to the two Levi embeddings. On
matrices the rational Weyl point is the permutation matrix. Evaluating
its conjugation on two indices of the same source block gives the stated
identity, including the order of entries within the block.
`exists_leviPointsHom_conjugatedFamily` applies this computation at every
block. The complementary coordinates are those of the conjugate of the
original tuple, independently of the new value at $i$.

`DatumGramContour.datumPermutationOperator_hasBlockCoefficientTests`
uses these formulas for an input cuspidal section, assuming the cuspidal
realizations are trivial on the split centre, the additive adelic quotient
is compact, and the permutation integral satisfies `datumPermutationDominated`.
For each compact evaluation point and each target block, the conjugated family
satisfies the one-block hypothesis of `datumLeviSlice_mem_translatedCoefficientSpan`.
The integral theorem `datumPermutationOperator_hasCoefficientTests` therefore
gives all compact tests for the corresponding source realization. Finally
`datumLeviSlice_eq` identifies the normalized scheme slice with the matrix
slice, giving `HasBlockCoefficientTests` for the permuted tuple.
