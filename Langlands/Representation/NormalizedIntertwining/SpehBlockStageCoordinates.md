# Ordered coordinates for reversed segments

In the diagram of Mœglin and Waldspurger, §I.8, the permutation after undoing the
sorting reverses the order within each segment. Every factor of a given segment
has the same rank, so this reversal preserves the ordered list of fine block
sizes. `reversedSegmentShape_eq` identifies this list with the original segment
shape.

The proof uses the coordinate formula for the ordered flattening of the uniform
refinements of the coarse blocks. Consequently each inner coordinate has the
same matrix index in the coarse and fine descriptions. The coordinate
permutation for reordering entire segments then agrees with the coarse block
permutation by `blockPermutation_refinedPermutation`.

Sorting and then undoing the sorting preserves the shape, the block
representations, and the parameter function. The proofs use cancellation of
the permutation with its inverse at each fine position and heterogeneous
equality for the rank-dependent block representations.

