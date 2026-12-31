# Integral toral vectors along a tame apartment

`facetTameToralLattice` proves `FacetTameToralLatticeStatement`. For the
given tame descent embedding, take a point of the distinguished ground
apartment. One rational conjugation brings the geometric vectors of all
integral cocharacters of the chart into the image of the depth-zero Lie
lattice at the embedded point.

The proof combines the split lattice formula with convexity in the ground
building. By maximal split torus conjugacy, there is a rational element
`m` taking the distinguished split torus into the chart torus over the
separable closure. `exists_fixer` uses `Chart.adjoint_point_expand` to
show that the distinguished rational torus fixes the inverse translates
by `m` of all chart toral vectors.

To obtain an initial point, take a rational solution of the transport
equations from `Chart.Realizes.exists_position`.
`facetTameSplitFixedPoint_of_fullLattice` realizes the corresponding
split bounds by Lie lattices at a Galois-fixed point over the splitting
field. This point descends by the range condition on the embedding.
Chevalley coordinate descent gives a vector over the splitting field for
each integral cocharacter. Its toral entries are integers, and its root
entries vanish, so it belongs to the lattice at depth zero. Apply the
inverse of `m` to the vector and the point. Equivariance of the embedding
and of the Lie lattice gives membership at the new point.

For each such translated vector, `apartment_mem` considers the ground
points where it belongs to the depth-zero lattice after embedding. This
set is nonempty by the preceding construction. Injectivity of geometric
extension transfers the torus fixing identity to the splitting field,
so the set is stable under the distinguished rational torus. The
apartment clause of tame descent maps every translated chart affinely
into one upstairs. Hence the Lie lattice convexity theorem in
`KPLieLatticeConvex` gives chart convexity downstairs.
`apartmentMap_mem_of_torus_invariant_convex` now puts the entire
distinguished ground apartment in this set. The same element `m` works
for every cocharacter.
