# The unitary line as the multiplier kernel

Let $\tau$ be adjoint to the line with coefficient $a$ for $\sigma$, as
expressed by `IsFrameAdjoint`. Suppose a homomorphism $p$ from the slice for
$\tau$ admits `HasSliceMultiplierCoordinates`.
`IsFrameAdjoint.multiplierKernelEquiv` identifies `adelicFrameLineGroup σ a`
with the kernel of the range restriction of $p$ as a topological group.
`map_frameLineDiagonal_multiplierKernelEquiv` identifies its rational diagonal
subgroup with the rational slice subgroup restricted to that kernel.

The construction takes the product of `realInclusion` and `finiteInclusion`.
At the finite adeles the map is an embedding because the first coordinate of
the underlying similitude recovers the line isometry as a unit. At infinity
`isOpenEmbedding_realInclusion` supplies the embedding. The image in each
component is precisely the set of elements with multiplier one by the
adjoint identification of the line isometries with the unitary group.
`HasSliceMultiplierCoordinates.mem_ker` thus computes the image of the product.
Restricting its codomain gives the desired bijective embedding.

For a rational isometry the multiplier is one, so the scaling in the real
slice projection is trivial. This gives `sliceInclusion_diagonal` by scalar
extension. Conversely a rational similitude giving a point of the kernel has
finite adelic multiplier one. The scalar embedding of the rationals into the
finite adeles is injective, so the rational multiplier already equals one.
`mem_range_unitaryInclusion` and the adjoint equivalence then give the rational
line isometry.
