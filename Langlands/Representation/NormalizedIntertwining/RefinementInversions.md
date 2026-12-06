# Inversions of refined block permutations

For `refinedPermutation B S σ`, the refined block at an inner position within
coarse block `σ⁻¹ i` moves to the same inner position within coarse block `i`.
The lemma `refinedPermutation_apply_val` computes its flattened index from the
target block shape and the permuted refinement.

The proof of `mem_refinedPermutationInversions_iff` uses lexicographic order on
the flattened indices. Two refined blocks in the same outer block keep their
relative order. For blocks in different outer blocks, their relative order is
the order of those outer blocks, before and after the permutation.
`refinedInversionEquiv` consequently indexes each refined inversion by a coarse
inversion and a choice of one inner block on each side.

The map `refinedParameter` repeats the parameters along the outer-block labels
and adds the prescribed inner exponents. In `exists_refinedChamber_bound`, a
bound on the sum of their absolute values controls both shifts in any refined
inversion. Increasing the coarse real-part bound by twice that sum therefore
puts every refined inversion difference in the required chamber.

These are combinatorial consequences of the permutation of whole intervals in
Mœglin–Waldspurger's refinement argument. [Original paper, p. 639](https://numdam.org/item/ASENS_1989_4_22_4_605_0/)
