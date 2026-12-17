# Rational quotient mass of the multiplier kernel

Let $a$ be a rational hermitian level with adjoint involution $\tau$.
For a slice multiplier map $p$ with the specified real and finite coordinates,
`IsFrameAdjoint.multiplierKernelEquiv` identifies the adelic group of line
isometries with the kernel of the corestriction of $p$ to its image.
`IsFrameAdjoint.frameLineKernelMeasure` pushes a measure on that kernel
forward along the inverse isomorphism.

When the underlying rational algebra is a division algebra,
`IsFrameAdjoint.kernel_quotient_mass` computes the mass of any quotient measure
compatible with kernel Haar measure and counting measure on the rational
subgroup of the kernel. It equals the transported measure of `frameLineDomain`.

The argument derives this identity from the finite fundamental domain in
`HermitianLineVolume`. First, `map_frameLineDiagonal_multiplierKernelEquiv`
identifies the two rational subgroups. Transport of compatible measures by
`isCompatible_map_count` thus gives a compatible measure on the quotient of
the line group and preserves total mass. Second, `frameLineDomain_finite`
and `LeftCosetSpace.HasFiniteDomainMass.compatible` provide a compatible
measure there with the asserted mass. The line group is Polish by local
compactness, second countability and the Hausdorff property. Discreteness of
the diagonal ensures that it is closed and its counting measure is finite on
compact sets, so uniqueness of compatible measures identifies the two.
