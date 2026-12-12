# Cyclic action and regularity on similitude Levi factors

For a standard similitude Levi with a common block shape, `leviMiddleProjection` projects onto the middle similitude group with its antidiagonal form. Its matrix is the middle diagonal block, and its multiplier is the multiplier of the original Levi element.

The cyclic action on this projection agrees with the action in the smaller rank. For a Levi with no middle block, the generator acts on the remaining multiplier factor via its action on units. The norm tests in `isLeviNormOf_iff_leading_middle` and `isLeviNormOf_iff_leading_multiplier` combine linear norm conjugacy on each leading block with the smaller similitude norm or scalar norm, respectively. Mapping the ordered cyclic norm to the middle linear matrix gives the ordinary ordered norm on that block.

Reindexing the ambient matrix gives a block diagonal matrix in each coefficient field. Its characteristic polynomial is the product of those of the blocks. Each factor divides the ambient polynomial, so regularity of the ambient element gives separability on every block, including regularity of the middle similitude element. In the field case, separability descends along a component evaluation to the coefficient field.

These are block-coordinate calculations for local Levi descent, as in Clozel, *Duke Mathematical Journal* 61 (1990), Lemma 2.12, and Labesse, *Astérisque* 257 (1999), Proposition 3.7.2.
