# Supercusp forms on local slices of a covering test

`HasSupercuspSlices` requires every function $u\mapsto f(xi(u)y)$ on a
finite-place cover to be a supercusp form in the sense of
`IsCoverSupercuspForm` in `KPTraceComparisonStatement`. Here $i$ maps the
local cover to the global group and $x,y$ range over the global group.

`IsCoverSupercuspForm.block_integral` extends the coordinate calculation in
`generalLinearCuspFormLocalVanishing` to a homomorphic lift $t$ of the
two-block group. The projection of $t$ is a topological embedding onto
the two-block unipotent radical, using `twoBlockUnipotentEquiv` after an
entrywise homeomorphism of matrix spaces. Thus $t$ is a topological
embedding and the projection is injective on its range. Transporting the
additive Haar measure by $t$ gives a Haar measure on that range, to which
the local supercusp condition applies.

`HasSupercuspSlices.hasZeroBlockIntegrals` assumes that $i$ is continuous
and injective, its image contains the global kernel, its projected
coordinates are the local projection at the chosen place and the identity
elsewhere, and the local projection is proper. Under these assumptions the
slices imply `HasZeroBlockIntegrals` for a continuous global projection on a
Hausdorff group. In fact, composing $i$ with projection and evaluation at
the chosen place gives the proper local projection. Hence $i$ is a closed
embedding. Any lifted block supported at the place belongs to its image by
surjectivity of the local projection and the kernel hypothesis. Pulling
the block homomorphism back through $i$ gives the continuous local lift
needed above. The matrix entries in the two completion models correspond
under the inverse of `adicComparison`.
