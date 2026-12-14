# Comparison against arbitrary generic blocks

`SelfDualComparisonAgainstAll` fixes a first smooth representation and requires the signed rectangular formula for every generic second representation of positive rank and every choice of its central character. The carrier universe here is the maximum of the field and auxiliary representation universes. All measures come from the supplied self-dual additive measure.

The proof uses strong induction on the second rank. A generic block which is not supercuspidal embeds in a product of two smaller generic representations by `hasGenericBinaryEmbedding`. The comparison for this block then follows from `selfDualLeviPairComparison_of_embedding` and the two induction hypotheses. This proves that supercuspidal tests suffice.

First take the fixed representation supercuspidal. The tests follow from `selfDualSupercuspidalComparison`. For an arbitrary fixed representation, reflect each supercuspidal test, exchanging the order of the blocks and negating the additive character. Reflection preserves supercuspidality, and the negated self-dual datum has the same underlying Haar measure. The result just proved supplies the reflected test. Applying the same induction finishes the comparison in both arguments.
