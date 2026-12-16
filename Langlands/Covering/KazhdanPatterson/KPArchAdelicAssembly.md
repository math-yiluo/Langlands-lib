# Two product maps for the adelic groups

`KPArchRadial.linearAssembly` is the inverse of `AdelicGL.split`. The cover
version `coverAssembly` uses both `kpPureArchimedeanSubgroup` and
`kpFiniteAdelicCover` inside the full adelic extension. Its product map
sends $(a,b)$ to $ab$. In particular both restrictions are the subgroup
inclusions, even in the presence of a common central subgroup.

The projection `finiteProjection` is the finite component of the adelic
projection on the subgroup with trivial infinite image. The proof of
`finiteProjection_cover` follows the restriction argument for the infinite
component in `KPPureArchimedeanCoverProof`. Every purely finite linear
element admits a lift in this subgroup. For an open set in the full cover,
the projected image of its restriction is the preimage of the full projected
image under `AdelicGL.ofFinite`. This proves openness. Local injectivity
restricts from the full projection, whose finite central kernel also supplies
finiteness and centrality for the restricted kernel.

The homomorphism law for `coverProduct` uses
`kpCommute_archimedean_finite`. To factor an element, lift its finite linear
component and remove this lift by right multiplication by its inverse. The
remaining element has trivial finite projection. For properness, compose
multiplication with the full adelic projection and `AdelicGL.split`. The
result is exactly the product of the two restricted projections. Each is a
finite central cover and hence proper. Properness of multiplication follows
by continuity and the Hausdorff property of the full cover.
