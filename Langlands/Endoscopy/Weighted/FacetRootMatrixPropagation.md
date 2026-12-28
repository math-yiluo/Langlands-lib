# Common matrices for chart root vectors

Let $C$ be a chart over a local field $F$ and $S$ a split chart over its framed finite residue field $k$. Write $K=F^{\mathrm{sep}}$, $O=\mathcal O_K$ and $\Omega=\bar k$. For the tame frame $B$, `CommonMatrix B x z` means there is one matrix over $O$ giving $x$ over $K$ by inclusion and $z$ over $\Omega$ by the residue map `B.integerResidue`.

`RootMatrixPropagationStatement` concerns charts on the same root subset $R$ normalized by the same words on a possibly larger set. Assume `WaldspurgerGood N (ringChar k)` and that the rank of the character lattice is at most $N$. Take linear maps $X,Z$ from the respective geometric Lie algebras to square matrices of the same size over $K,\Omega$. Both send brackets to commutators and $Z$ is injective.

Use the simple roots of the pinning of $C$, indexed in $R$ by its Levi coordinates. Assume the following conditions.

* For each root, the images of the two corresponding toral coroot vectors have a common matrix.
* For each simple root, the images of the two root vectors have a common matrix.
* For the negative of each simple root, the images of the two root vectors are scalar multiples of the two images of one integral matrix. The two scalars can be chosen independently.

The conclusion asks for a common matrix for the two root vectors at every root, with the given normalizations.

This is an internal step toward the simultaneous root lifts in `FacetOriginLifts`. Its hypotheses separate the matrix comparison for the simple pairs from the consequences of the common bracket constants in `FacetSplitChartRelations`. The toral coordinates used here are the evaluations on a coroot in `FacetSplitChartBracket`.
