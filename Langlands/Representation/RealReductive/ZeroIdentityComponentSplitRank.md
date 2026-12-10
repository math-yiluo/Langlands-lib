# Split rank on the identity component of `⁰G`

The projection onto the Lie algebra of `⁰G` preserves brackets because its
complement is the central split Lie algebra. Composing with the Lie algebra
equivalence for the identity component gives a projection to the Lie algebra
of the identity component of `⁰G`. This projection commutes with the Cartan
involutions.

The inverse image of a θ-stable Cartan is nilpotent by central extension and
self-normalizing by surjectivity of the projection. It is θ-stable. Its
symmetric part contains the image of the symmetric part of the smaller Cartan
and the central split Lie algebra of the larger group. These subspaces are
disjoint by `eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup`. The finrank inequality
for their sum, with the dimension of the central split Lie algebra subtracted,
proves that the split rank bound descends.

This follows from the Lie algebra decomposition in `ZeroGroupLieAlgebra`
and the definition of split rank in `Cartan`. The central split Lie algebra
and the role of θ-stable Cartans are described by Wallach, *Real Reductive
Groups I* (1988), §2.3.
