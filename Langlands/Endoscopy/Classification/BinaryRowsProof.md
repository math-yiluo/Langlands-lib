# Deriving the binary component rows

`Langlands.Endoscopy.Classification.binaryRows` proves [`BinaryRowsStatement`](BinaryRows.md).

Use `Comparisons.character` with the assigned isolation to obtain the principal character relation. For the split index [BinaryRayProof](BinaryRayProof.md) supplies the character quotients, and [BinaryCountsProof](BinaryCountsProof.md) separates the labels via the determinant permutation.

For the nonsplit index [OrthogonalTestsProof](OrthogonalTestsProof.md) identifies the compact abelian identity subgroup of index two. [BinaryCharactersProof](BinaryCharactersProof.md) supplies the quotients for every label there. The isolated total bound translates to injectivity by `Isolation.free_iff`. In the alternative using identity comparisons, the Arthur shift is zero by temperedness. The principal relation and `distribution_shift` give a sum of traces equal to two. At the identity these are the dimensions of fixed spaces. `BinaryCounts.ofRanks` now gives injectivity from the determinant action.

In both cases `of_temperedTests` gives invariant positive forms and component temperedness. Translate injectivity and component temperedness back to the isolated counts using `free_iff` and `component_iff` with the same assignment. This proves the isolated clause of `ComponentRows`.

At a fixed degree combine these rows with the other component rows and use `ComponentEarlyRows.early`. Away from the binary indices the orthogonal identification rules out an abelian subgroup of index two as the identity component. Thus the component conclusion of `ComponentRows.stage` gives temperedness modulo the full center, which supplies the tests and hence the positive forms.
