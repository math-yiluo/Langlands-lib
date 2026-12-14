# Computing inertia with spanning words

This internal criterion combines the Gram limits for words with local constancy of inertia. It allows a family of word vectors spanning each fiber, together with a selection of as many words as the common dimension. The selected words have distinct multisets of letters. Their assigned signs are the products of the signs on the letters and belong to $\{1,-1\}$.

`WordFrame.eventually` takes the limits of the selected pairings. Their off-diagonal entries vanish by distinctness, while the diagonal entries have the specified signs. `eventually_inertia_diagonal` gives the sum of those signs as the inertia parameter along the filter.

For a nontrivial filter, a preconnected parameter space, and nondegenerate Hermitian forms on finite-dimensional fibers, `WordFrame.inertia` extends the result to every parameter. The constant-coefficient span of all the word sections maps onto each fiber by span induction. A second span induction in each variable gives continuity of the pairings, so `inertia_constant` applies. This argument needs no linear independence assumption on the selected words at a given parameter.
