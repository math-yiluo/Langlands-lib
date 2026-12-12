# Removing a split first differential

When the first differential is injective and its source is injective as a pair module, it has an equivariant retraction. The shortened cochain complex starts in the kernel of the retraction and retains the original complex from degree two onwards. The projection to that kernel subtracts an element of the image of the first differential and leaves the next differential unchanged.

`cochainSplitDegree` compares cohomology of the shortened and original complexes. The first term computes the former degree-one cohomology because every original degree-one cycle is congruent modulo boundaries to a unique cycle in the kernel of the retraction. Higher cohomology follows from equality of the remaining cycle and boundary spaces. This is the degree shift for a resolution whose first nonzero cohomology may occur above zero, as needed in the comparison of the flags in Mœglin–Waldspurger I.7.
