# Supercuspidal factors of adelic covering tests

For the adelic cover attached to restricted product cocycle data $D$,
`HasCoverFactor D v f u` says that after pulling $f$ back to the product
of local covers by `coverMap`, fixing all coordinates except $v$ gives a
scalar multiple of $u$. The scalar can be zero. For a product with finite
multiplicative support at every tuple, `hasCoverFactor_of_finprod` verifies
this property by removing $v$ from the support and taking the product over
the remaining finite set.

Suppose $e$ identifies the local cover at $v$ with another cocycle extension
and the factor is $u\circ e$ for a supercusp form $u$ on that extension.
`HasCoverFactor.supercuspSlices` lifts both translating elements to the
restricted product. The slice along the local embedding composed with
$e^{-1}$ is then a scalar multiple of a two-sided translate of $u$.
This gives the local supercusp condition for every slice.

Assume finite coefficients, local projections that are local homeomorphisms,
open lifted levels at almost all places and a projection-preserving
homeomorphism $e$ as above. The local embedding contains the kernel since
it sends local coefficients to global coefficients. Its projection is
supported at $v$ by the coordinate formulas of `KPLocalUnipotentLifts`.
The local projection is proper by openness and finiteness of the kernel.
`HasCoverFactor.hasZeroRadicalIntegrals` therefore applies the slice
criterion and then `hasZeroRadicalIntegrals_of_block` to a smooth covering
test. This proves vanishing for every compatible family of standard lifts.

Finally `kpTraceSupercuspProduct_traceClass` assumes positive rank, coefficients
of exponent dividing the degree, a rational splitting and a nonzero finite
right-invariant quotient measure. Take the complex span of smooth convolution
products whose right factors have the above form with $v$ and $e$ fixed and
$u$ allowed to vary. Any bounded operator acting by the corresponding
integral on the automorphic quotient is trace class. Indeed, the span lies
in `cuspidalProductSpan` for the family of lifts furnished by
`exists_kpTraceCoverProduct_traceClass`.
