# Local lifts of the archimedean projection of the adelic center

`kpCenterInfiniteProjection` is the composite of the inclusion of the center,
the adelic covering projection and projection onto the infinite places. The
results apply to the restricted product cocycle for the specified tame level,
with commutative coefficients. For the topological results the local covers
are topological groups, their projections are local homeomorphisms and the
lifted levels are open at almost all places.

Every central element projects to a scalar because the adelic projection is
surjective and the center of the general linear group is the range of the
scalar homomorphism. In particular, the center lies in the preimage of the
diagonal torus. Pulling back `kpAdelicTorus_small` to this subgroup proves
`kpCenterInfiniteProjection_small`. Every identity neighborhood in the center
contains a subgroup containing all sufficiently small elements in the kernel
of the archimedean projection.

For positive rank and nonzero covering degree $n$,
`kpCenterInfiniteProjection_local_lift` shows that given any identity
neighborhood $W$ of the infinite ideles, every sufficiently small central
element has archimedean projection equal to the scalar matrix of $a^n$ for
some $a$ in $W$. Indeed the unique projected scalar and its inverse are
continuous by evaluating a diagonal entry of the projection and its inverse.
The image of $W$ under the power map is a neighborhood by
`image_pow_mem_nhds_one_placeCompletion` on the finite product of infinite
places. These two neighborhood properties give the geometric hypotheses for
extending a character from scalar powers.
