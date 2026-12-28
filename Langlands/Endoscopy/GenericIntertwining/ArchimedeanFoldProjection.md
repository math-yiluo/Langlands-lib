# From folded labels to restricted weights

For three standard classical Levi lattices $L,M,N$, take signed permutations $a,b$ with `L.Relative M a` and `M.Relative N b`. Assume `ClassicalFold.Realizes` for the absolute and folded paths $A,T$ and `ClassicalWeight.Realizes` for the weight path $P$, defect and cocharacter sums for these same data. `ClassicalFold.Realizes.projection` constructs a `Path.Projection T P`. It allows the lambda factors of the folded path to be grouped on the weight path even for proper Levi subgroups.

## Signed representatives

A folded label can be the image of several absolute coroots. `signedRep` chooses one positive preimage of each positive label and takes its negative for the opposite label. Standardness gives disjointness of the two signs, and `fold_neg` gives the preimage property on the negative side. These choices are used solely to assign one factor per folded label. No uniqueness of the preimage is claimed.

The projection sends a label to the restriction of its chosen coroot to the split centre of $L$. The signs in $T$ are those of that coroot and its two successive transports. This follows by applying `ClassicalFold.mem_labels` at all three vertices and commuting folding with each signed action using `ClassicalFold.step`.

## Restriction to the split centre

If the restriction vanishes, the positive member of the pair of opposite absolute coroots is in the Levi. The relative condition preserves its positivity by `ClassicalWeight.based`. Commutativity with restriction carries zero to zero, so this applies again at the second step. The original signed coroot therefore has constant sign. Zero lies outside the signed weight support.

For nonzero restriction, the evaluation identity for the weight transport prevents the transported restriction from vanishing. At each vertex positive coroots of nonzero restriction contribute positive weights, and disjointness of the signs excludes the negatives. The three signs thus agree with the signs on the weight path. This verifies the other alternative of `Path.Projection.signs`, giving the inversion and return product comparisons from `ArchimedeanRegroup`.
