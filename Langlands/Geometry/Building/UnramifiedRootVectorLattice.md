# The tangent lattice of a vector root group

Let a split torus act by conjugation through its homomorphism to a smooth
affine group over a field \(k\). For a nonzero character \(a\) with no higher
root multiples, `vectorRootPointLie` composes the intrinsic additive
identification of \(U_a(k)\) with its weight space and the inclusion into the
generic Lie algebra. The coefficient ring of the generic Lie algebra can be
any commutative ring mapping to \(k\).

For a representative \(j:U\to G\) of \(U_a\) with weight coordinates,
`mem_map_lieLattice_iff_vectorRootPointLie_of_coordinates` takes a smooth
affine integral model of \(U\) over a domain with fraction field \(k\). Assume
that homomorphisms of generic fibres preserving integral points extend from
smooth models and that the point coordinates form the lattice given by an
invertible matrix. Construct the smooth vector model of that lattice.
Equality on points gives equality of the two Lie lattices by extension of
the identity homomorphism in both directions. The weight coordinates of each
point equal the Lie coordinates of the lift of its intrinsic Lie vector
along \(dj\). Every Lie coordinate occurs, so the differential sends the Lie
lattice exactly onto the intrinsic Lie vectors of the integral points.

For a connected reductive quasi-split group with a maximal split torus,
`exists_vectorRootCoordinateLattice` works with a compatible apartment and a
surjective integer-valued valuation with Henselian valuation ring. It obtains
the root-field description of the depth subgroup from
`quasiSplit_exists_rootPointLieEquiv_filtration_iff`. The coordinate equivalence
transports the finitely generated spanning depth lattice of the finite
separable root field to the space of point coordinates. A basis over the
discrete valuation ring then gives the invertible matrix.
`MaximalUnramified.BuildingData.exists_vectorRootCoordinateLattice` specializes
this result to the maximal unramified field of a nonarchimedean local field.
The normalized valuation ring and `fixedFieldIntegers` have the same inclusion
into that field, so the same matrix works over either ring.
