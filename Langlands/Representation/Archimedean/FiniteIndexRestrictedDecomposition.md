# The internal decomposition of a finite-index restriction

For a finite-index normal subgroup \(H\) of \(G\),
`IsFiniteOrthogonalConjugateDecomposition` describes an internal finite
orthogonal decomposition of an action of \(H\). Each closed invariant subspace
is unitarily equivalent to the inducing action precomposed with conjugation by
a representative in \(G\). Orthogonality gives independence, and the supremum
of the subspaces is the whole carrier.

`isFiniteOrthogonalConjugateDecomposition_of_inducedEmbedding` proves this
property for an action with a closed isometric embedding into the restriction
of finite-index induction from an irreducible unitary action. The theorem
applies the finite-dimensional commutant argument of
`FiniteIndexInductionDecomposition` to the range of the embedding and
enumerates the resulting irreducible subspaces by a finite ordinal. Taking
preimages along the embedding preserves their closedness and orthogonality.
Their images span the range, so their preimages span the original carrier.
The embedding restricts to a surjective linear isometry on each preimage.
Composing it with the coordinate intertwiner for the corresponding irreducible
block gives the claimed equivalence.
