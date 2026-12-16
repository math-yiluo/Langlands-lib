# Scalar extension of GL lattices

`Langlands.GroupScheme.Loop.latticeBaseChange` proves `LatticeBaseChangeStatement`.
Let $f:A\to B$ be any map of commutative rings. Set $R=A[[t]]$, $S=B[[t]]$
and $T=B((t))$. The extended lattice is defined as the $S$-span of the
coefficient images of $L\subseteq A((t))^r$.

The proof checks compatibility of coefficient change on the puncture with
the disc map, hence semilinearity. The identity law follows from the span
of a submodule, and the composition law follows by span induction and the
image of each generator. The upper bound is preserved by span induction.
For the lower bound the shifted coordinate vectors on the new disc all
come from the old disc. Expanding a column in the coordinate vectors
gives the inclusion on the whole shifted standard lattice. A lower bound
also supplies fullness after inverting $t$, by clearing the denominators of
an arbitrary Laurent column and multiplying it into the lattice.

To compare with the tensor product, use `Lattice.isBaseChange` for the
punctured frame and then extend the Laurent coordinates to $T$. This
identifies $T\otimes_R L$ with $T^r$ by coefficient change. The map
$S\otimes_R L\to T\otimes_R L$ is injective because $S\to T$ is injective
and $L$ is projective, hence flat over $R$. Tensor induction identifies
the composite with the $S$-linear extension of the original coefficient map.
Its range is exactly the defining span. This gives the desired equivalence
on generators and transfers finiteness and projectivity to the new lattice.
The bound provided by `latticeBounds` gives fullness as above. No flatness of
$f$ is required.
