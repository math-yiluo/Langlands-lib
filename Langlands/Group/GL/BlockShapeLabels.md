# Block shapes defined by consecutive labels

For labels $f$ on `Fin n`, `BlockShape.ofLabels f` partitions the coordinates into maximal consecutive intervals with constant label. This finite construction is used to form standard Levis from the real parameters of torus characters.

`labelBreaks f a` counts changes before reaching position $a$. The count starts at zero and increases by at most one at each step. Each value up to the final one is attained. Thus the fiber sizes used for the blocks are positive and sum to $n$. The empty sequence gives zero blocks. By comparing the partial sums `runOffset` of the sizes with the positions, `coordinateBlock_ofLabels` identifies the block number with this count.

When each label has an interval as its fiber, equality of labels is equivalent to equality of blocks. Indeed, the difference of the two counts records exactly the changes between two positions. A separate calculation recovers any block shape from its relation of belonging to the same block, by counting the blocks and the coordinates in each. Reversing the shape and reversing coordinates together preserve this relation, by the formula for the partial sums of reversed block sizes.
