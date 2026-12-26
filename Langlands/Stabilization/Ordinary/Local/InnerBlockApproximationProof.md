# Weak approximation in a basis and descent of invertibility

`innerBlockApproximation` proves `InnerBlockApproximationStatement` for the equal-field approximation argument in Arthur, *A stable trace formula III*, §8, Lemma 8.2, p. 126.

## Approximation in the underlying algebra

Choose an $F$-basis $b$ of the finite-dimensional algebra $A$. At each completion $L$, the scalar extension of $b$ is an $L$-basis of $L\otimes_F A$. The coordinates of $1\otimes x$ in this basis are exactly the images in $L$ of the coordinates of $x$ in $b$.

Apply `denseRange_numberFieldFiniteCompletionDiagonal` to each basis coordinate. Reconstruction in the local bases is a continuous surjection from the product of the local coordinate spaces to the product of the scalar extensions. The diagonal of $A$ therefore has dense range in the product of the algebras.

## Passing to units

`BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal` identifies the unit group of each local algebra with an open subspace. There are only finitely many places under consideration, so an open neighborhood in the product of the unit groups has open image in the product of the algebras. Approximation produces an $x\in A$ whose diagonal lies in this image.

At any archimedean place the map $a\mapsto 1\otimes a$ is injective by the coordinate formula, and $1\otimes x$ is a unit. Thus left multiplication by $x$ on $A$ is injective. As a linear endomorphism of a finite-dimensional space it is bijective, which implies $x$ is a unit. This gives density of the diagonal of $A^\times$.

Finally intersect that dense image with the given open subset. Equality of the function with zero extends to the whole open subset by continuity there.
