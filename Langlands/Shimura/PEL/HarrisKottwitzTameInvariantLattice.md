# A tame-level invariant lattice for the integral Harris functor

`HarrisKottwitzPrimeLocalDatum.tameInvariantLattice` intersects the preimages
of the reference lattice under right multiplication by all elements of
the coarse tame level. Right multiplication by an element of this level
permutes the conditions in the intersection. The resulting submodule is
preserved by all such multiplications.

`AwayFrame.tameInvariantImage` transports the submodule into the rational Tate
module at a geometric point. The path law identifies two frames along any
finite étale path up to a change by an element of the level. The intersection
submodule is invariant under that change, so the two images are transported
to one another.

If a finer normal subgroup preserves the reference lattice, the
conditions in the intersection are indexed by the finite residual group.
For each translated basis, the ordinary away Tate lattice bound supplies
a prime-to-\(p\) multiplier. Their product, together with a multiplier
bounding the reference image, bounds the intersection in both directions.

On a connected base, `nonempty_tameInvariantModel` uses these bounds
and monodromy invariance at one geometric point to realize the lattice
by an abelian scheme in the prime-local isogeny class. The same abelian
scheme realizes the required lattice at every point by naturality of
Tate transport.
