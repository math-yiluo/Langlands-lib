# Scalar extension at a normalized Harris level

Let \(D\) be a division datum with Harris signature charts and let \(U\)
be a compact open finite level. For a representation \(P\) of the
rational similitude group over a characteristic-zero field \(K\),
`normalizedLevelSections U P` is the representation on all sections of
the normalized adelic level set with values in \(P\).
The rational group acts on the argument through the normalized
diagonal and on the value through \(P\).

`normalizedLevelSections_scalarComparison` proves that the pointwise
coefficient unit for a field extension \(K\to L\) induces a bijective
scalar comparison on group cohomology. It also proves that the
cohomology is finite-dimensional when \(P\) is finite-dimensional.

The normalized double coset representatives give a finite family
meeting every rational orbit once. At each representative the
stabilizer is isomorphic, by the real chart map, to a discrete
cocompact subgroup of the Harris unitary group. The coefficient
representation is transported by this isomorphism. The group
cohomology isomorphism commutes with the canonical scalar comparison
by naturality for group restriction, so the scalar extension and
finite-dimensionality results for compact Harris ball quotients apply
to the original stabilizer. The finite-orbit comparison in
`OrbitScalarComparison` gives both conclusions for section cohomology.
