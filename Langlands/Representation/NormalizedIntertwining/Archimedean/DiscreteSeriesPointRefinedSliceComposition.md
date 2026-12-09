# Range comparison for a composition on coarse compact slices

`RefinedSliceCompositionRangeStatement` compares a composite of two fine
maps with a third fine map to the same target, over \(\mathbb R\) or
\(\mathbb C\). Their inducing data refine a common coarse shape with
complex inner exponents and common outer exponents. Smooth compact
Iwasawa factors are supplied for the ambient group and each coarse block,
and the fine blocks of both sources and the common target are admissible.
Each map acts on coarse compact slices by a tensor of inner intertwiners.
If the range of the composite inner map equals that of the comparison
inner map on each coarse block, the two fine ranges agree.

On the span of products of inner vectors, the tensor of the inner
composites acts by the composite of the two tensors. The scalar extension
of each inner map agrees with the map on its own induced space, so this
identity applies to the coarse compact slices of the source. Applying
`refinedSliceRange` to the fine composite and the comparison map proves
the range equality. This allows an inner range comparison to be used in a
larger induction with the other blocks retained.
