# Meromorphic families in the induction-in-stages models

In *Le spectre résiduel de GL(n)*, §I.11, p. 641, Mœglin and Waldspurger replace each presented
block by its inner inducing blocks, then add its coarse exponent to all the inner exponents.
For a permutation of the coarse blocks, the target refinement moves the inner blocks together
with their coarse block. `permutedFlatten_blocks_heq` and `permutedFlatten_parameter_heq`
identify the flattened blocks and exponents by comparing their coarse and inner indices.
`refinementTargetEquiv` uses these identities to transport the compact-finite function models.

`exists_refinementFamily` first pulls back the refined family along the affine exponent map.
The source induction equivalence acts on compact restrictions by the tensor of the block
equivalences followed by a fixed restriction to the refined Levi and multiplication by the
inverse inner inducing character. The same computation for the permuted shape gives a
parameter-independent map on the target compact restrictions. Injectivity of compact
restriction gives the corresponding identity for the inverse target equivalence.

Composition with these two maps preserves holomorphy of the numerator and leaves the
pulled-back denominator as it stands. The resulting numerator satisfies the stated
commutation identity with the source and target equivalences.
