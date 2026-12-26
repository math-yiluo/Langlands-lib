# From bounded scalar approximation to general linear blocks

`boundedBlockApproximation` proves `BoundedBlockApproximationStatement`. It treats the density and vanishing argument in general linear block coordinates from Arthur, *A stable trace formula III*, §8, pp. 125–127, Lemma 8.2. It uses elementary matrices in place of the passage through maximal tori.

## Ordinary approximation

The lemma `unrestricted` applies `denseRange_numberFieldFiniteCompletionDiagonal` independently to every entry of a matrix. The ambient space consists of matrices over all archimedean completions and the finite completions in $S$. The corresponding product of general linear groups embeds openly there by `RankinSelberg.isOpenEmbedding_generalLinear_val`. Thus each open neighborhood in that product contains the localizations of a single matrix over $E$. Its determinant is nonzero since it becomes nonzero at an archimedean place. This gives density of all rational invertible matrices.

## The compact subgroup constraints

Let $H$ be the closure of the localized image of `integralAway S n U`. It is a subgroup. The proof defines `approximable` as its inverse image in $\mathrm{GL}_n(E)$, then shows that this subgroup contains two families of generators.

* For an invertible diagonal matrix, apply `boundedApproximation` independently to every diagonal entry. The local map forming a diagonal matrix is continuous, and integral unit parameters give integral entries for both the matrix and its inverse.
* A transvection with nonzero coefficient is a continuous function of a single multiplicative parameter at every place. The inverse has the negative coefficient, so integral unit parameters suffice here too. A zero coefficient gives the identity.

The two constructions commute with localization. Thus each generator localizes to a point of $H$ by continuity and density of the allowed parameters. The induction principle `Matrix.diagonal_transvection_induction_of_det_ne_zero` gives the same assertion for every invertible rational matrix. Ordinary approximation now gives the first density conclusion.

## Vanishing

For the set $U$ lying over completely split places outside $V$, `BoundedApproximation.splitPlaces` gives the prime norm hypothesis. Apply density to each block and take the product. Its intersection with the given open set $O$ is dense in $O$. On this intersection the vanishing hypothesis applies, since the rational matrices can be chosen independently across the blocks. Continuity on $O$ extends equality with zero to all of $O$.
