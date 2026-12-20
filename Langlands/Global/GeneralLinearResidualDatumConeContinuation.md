# Choosing the cleared family on its individual cones

For a Gram contour with coroot chart, `HasConeBounds` requires each
numerator $R_i$ to satisfy `RegularOnInversionCone` for the permutation
`weylSlot hc i`. The estimates can depend on the permutation.

`HasConeBounds.numerator` divides each $R_i$ by the product $P_i$ of
$s_j-s_h-1$ over its equal-label inversions. This quotient and $R_i$
satisfy `IsInversionNumerator`. Indeed the ordered chamber is contained
in every inversion cone, so the intersection of the finitely many open
analyticity loci contains that chamber. On this intersection the
cleared identity holds wherever $P_i$ is nonzero. On each bounded real
slice, `exists_common_polynomial_bound` takes upper bounds of the finite
sets of constants and exponents and uses $1+\|s\|\ge 1$.

`HasInitialInversionProducts.continueOnCones` constructs an
`IsInversionContinuation` with these additional bounds. For each initial
coefficient choose a representative from its `inversionProductSpan` and
apply `admitsConeClearing_of_mem_inversionProductSpan`. Take one threshold
at least one and at least every threshold for the initial representatives
and their clearing identities. When all ordered real gaps exceed it,
none of the $P_i$ vanish, so the quotients agree with the specified
initial coefficients. This refines the simultaneous continuation in
`GeneralLinearResidualDatumInversionContinuation` by retaining the
domains from the individual products.
