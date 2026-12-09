# Range of an intertwiner acting by a tensor on coarse compact slices

Fix a common coarse block shape over \(\mathbb R\) or \(\mathbb C\), with
smooth compact Iwasawa factors for the ambient group and every coarse block.
The source and target fine data refine this shape and have admissible
inducing blocks, complex inner exponents, and common complex outer
exponents. `RefinedSliceRangeStatement` considers a map between these
inductions that acts on each coarse compact slice as the tensor of inner
intertwiners. Its range consists of the target functions whose coarse compact
slices lie in the span of products of elements of the inner ranges.

The forward implication follows by tensoring the inner maps on each slice.
For the reverse implication, `complexNormalizedInductionStages` identifies
the fine function spaces with the inductions of the inner coefficient
blocks. Each product of vectors from the inner ranges lifts by taking one
preimage in each factor. Linear combinations give the pointwise range
condition for `compactInducedRange`, which lifts the slices to a single
source function. Injectivity of compact restriction identifies the image of
that function with the specified target. This is the induction-in-stages
step that allows a local image calculation to retain spectator blocks.
