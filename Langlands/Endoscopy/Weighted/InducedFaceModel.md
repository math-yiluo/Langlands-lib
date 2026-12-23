# Integral face comparison for induced rows

This is a reduction of the local compatibility needed in the weighted
splitting and cancellation of Halleck-Dubé, Lemma 16.14 and §16.15.
The geometric input is `LocalFaceModelStatement` over the fixed
equal-characteristic field and unramified quotient.

Consider an induced datum $B$, a cut $A$ of its Levi interval, and an
independently specified datum $B'$ at the resulting node. The roots of
this node are the image of the roots of $A$ in the original index set.
`InducedDatum.exists_face_index` identifies the indices of $B'$ with
the indices in $A$ by inverting this injection on its image.

`InducedBlocks.ClassModel.embeddingOfModel` chooses a rational cocharacter
whose zero set is $A$. If $e_B,e_{B'}$ identify the two character
lattices with the original lattice, use $e_B^{-1}e_{B'}$ as pullback.
The root equalities, coroot pairings, equivariance and base Levi
membership tests all agree after passage to the original datum.
Applying the geometric input now gives an integral model immersion.
Its base Levi isomorphism and torus comparison give the embedding.
For arbitrary class coefficients the additional condition in
`Embedding.toMatch` is still required.

For coefficient one, `InducedBlockFamily.matched_of_model` supplies
the retained-place comparisons at all strict cuts. With standard
measures on the induced rows, `PeelBlocks.equation_of_face_model`
therefore derives the local equation from compatibility on the removed
block, the comparisons on the whole and removed sets of places in
each Levi, and nonvanishing at the bottom of the removed block.
