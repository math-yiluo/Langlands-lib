# Orthogonal sums under induction of a scalar extension

`HilbertRepresentation.IsOrthogonalBlockSum` retains the equivariant
isometries, pairwise orthogonality and surjective sum map from
`IsOrthogonalSumOf` and allows reducible summands. This distinction matters
when induction is performed in stages. An intermediate coefficient can split
further after the next induction. `IsOrthogonalSumOf.blocks` forgets
irreducibility. `IsOrthogonalBlockSum.refine_of_equiv` uses
`isOrthogonalSumOf_sigma_of_equiv` to combine irreducible splittings of the
blocks and transport the result across an equivariant isometry equivalence.

Let $H\le U\triangleleft G$ with $G/U$ finite. Suppose every element of
$U$ has the form $x$ or $xc$ with $x\in H$. Suppose a representation of $H$
and each block of a finite orthogonal decomposition have extensions to $U$
with the same scalar action of $c$. Given finite-index induction models of
all these extensions, `IsScalarExtensionInduction.orthogonalBlocks` exhibits
the model of the whole representation as an orthogonal block sum of the
individual models.

The two forms of an element of $U$ imply that the original embeddings
intertwine the extensions. In the finite coset model, apply each embedding
pointwise. The formula for `finiteIndexInducedAction` gives equivariance,
and the sum formula for the inner product gives isometry and orthogonality.
Decompose a vector separately at every coset and group its coordinates by
block to prove surjectivity. Finally, when $c$ belongs to $H$,
`IsScalarExtensionInduction.scalar_on_subrepresentation` recovers its scalar
action on each subrepresentation by injectivity of the embedding.
