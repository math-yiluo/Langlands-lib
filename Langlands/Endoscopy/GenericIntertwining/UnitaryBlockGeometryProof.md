# Computing the unitary fibres in cut coordinates

`unitaryBlockGeometry` uses `Unitary.splitCenter_iff` to describe a central cocharacter by its coordinates. They are constant on equal cut labels and take opposite values at reversed positions. The negative cut label function itself has both properties. Evaluating on this cocharacter, the Levi level, separates distinct labels. These observations give both equality tests, on the split centre and on the ambient lattice where the restricted weight is extended by zero.

At a position of label zero, reversal preserves the label and negates every central coordinate. Such a coordinate is therefore zero in the integers. Conversely, evaluating a zero coordinate at the level gives label zero. This argument also gives the vanishing test for restricted weights. Reversing an index exchanges the two indicator functions in the definition of its signed block, negating the block.

The label on an initial interval is its strictly negative key, so the weight takes a positive value at the level. The position map is injective and every position with this key is in its image. This gives the required equivalence onto the fibre. The same argument at label zero uses the middle position map.

Finally, the sum of the coordinate vectors in one interval evaluates to the indicator of its key. For a matching label this follows by reducing the sum to its unique matching summand. For every other label all summands vanish. Reversing the positions evaluates the same sum at the reversed argument, hence gives the indicator of the negative key. Subtraction recovers the signed block at every coordinate.
