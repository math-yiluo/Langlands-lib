# Compatibility of a change of coarse order with the flattened inducing data

`permuted_copyData_heq` compares the two flattened lists obtained by permuting
outer blocks before or after taking their refinements. The lift keeps each block's
internal factor order. Labels therefore identify the positions, ranks, inducing
blocks and shifted parameters in the two lists. Heterogeneous equality records
the comparison before identifying the shapes.

`refinedPermutation_mul_heq` applies the same labels to two successive permutations.
The lift of the second factor on the intermediate shape is the composition of
the lift of the product with the inverse lift of the first factor. This is the
permutation compatibility under refinement used in Mœglin and Waldspurger,
*Le spectre résiduel de GL(n)*, §I.11, printed p. 641.
