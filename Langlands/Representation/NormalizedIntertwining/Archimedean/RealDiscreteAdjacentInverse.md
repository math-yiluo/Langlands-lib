# The normalized cocycle for real discrete series

This module proves the real discrete-series case of the normalized cocycle in Mœglin–Waldspurger, §I.1(1), printed p. 607. It supplies the composition identity for the segment diagram of §I.8(ii).

`realDiscreteSeriesAdjacentInverse` proves the cleared composition identity for opposite adjacent permutations. Each discrete-series block is realized as a distributional quotient of a principal series given by its ordered characters. The two real unnormalized quotient squares identify the coarse composite with the descent of the composite on the character refinement, including after restriction to repeated parameters. Permuting the inducing blocks by a permutation and its inverse restores the product distribution.

On the common regular open set of the presentations, the opposite normalization ratios agree in product with those of the refinement. The normalized singleton cocycle makes the fine composite the identity. Surjectivity of the induced quotient makes the normalized coarse composite the identity on the same open set. Holomorphic continuation of the cleared numerators gives the meromorphic identity.

`realDiscreteSeriesNormalizedCocycle` combines the adjacent inverse identity with length-additive composition.
