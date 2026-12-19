# Computing the multiplier kernel volume on the plane stabilizer

`counting_quotient_mass_map` treats a topological group isomorphism carrying
one subgroup onto a discrete subgroup of a second countable locally compact
Hausdorff group. For an ambient Haar measure and a compatible quotient measure
with counting measure on the subgroup, the total quotient mass is the image
Haar measure of the chosen Borel fundamental domain. This equality holds in
$[0,\infty]$.

Indeed, `isCompatible_map_count` transports the quotient integral formula.
By `fundamentalDomain_unique`, the indicator of the fundamental domain sums
to one on each orbit. Applying `IsCompatible.lintegral_eq_lintegral_mul_comp`
to the constant function one with this normalizing function gives the result.

In the rational hermitian setting, `IsFrameAdjoint.adelicEquiv` identifies
the line groups with the real and finite unitary groups of the adjoint.
`linePlaneEquiv` follows this by the plane chart of `HermitianAdelicPlane`.
Both maps carry rational points onto rational points, so discreteness of the
line diagonal implies discreteness of `planeDiagonal`. `planeProduct` is the
pushforward of `frameLineProduct` by this composite.

`IsFrameAdjoint.kernel_plane_mass` applies the general formula to the inverse
of `multiplierKernelEquiv` followed by `linePlaneEquiv`. Consequently, the
kernel quotient mass can be evaluated on the plane fundamental domain with
the successive pushforwards of the kernel measure. The argument uses the
rational subgroup calculation from `HermitianFrameLineKernel` and requires
no compactness of the rational line quotient.
