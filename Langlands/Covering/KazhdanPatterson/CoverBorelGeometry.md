# Geometry of the lifted upper triangular parabolic

The cocycle cover is given the topology of its open local splitting. For any block
shape \(B\), `kpRadicalSection` is the canonical homomorphic section over the block
unipotent subgroup, and `continuous_kpRadicalSection` uses the continuity theorem
for that splitting. If \(p\) lies in the lifted block parabolic, the proof of
`continuous_kpParabolicTriple_projection` takes the unipotent part of the projected
matrix and applies this section. Removing the resulting lift leaves an element of
the lifted Levi. Uniqueness of the Levi factorization then expresses the Levi
projection as a continuous map.

`kpExtension_sigmaCompactSpace` uses finiteness of the coefficient kernel to pull
back the linear group's countable compact cover. `kpParabolic_compactSpace` uses the
compact image of the integral matrices and their surjectivity onto the parabolic
quotient in `QuotientCompactProof`. For singleton blocks the lifted unipotent radical
is topologically isomorphic to the upper unipotent group through the splitting. Its
exhaustion by compact subgroups transfers along that isomorphism and implies
unimodularity, as recorded by `kpBorelRadical_isLimitOfCompactSubgroups` and
`kpBorelRadical_isUnimodularModulus`.

For singleton blocks the linear block-parabolic double-coset classification is
indexed by all permutations. `kpBorelDoubleCoset_bijective` lifts it along the
projection, using the inverse of each lifted permutation matrix as the double-coset
representative in the linear and covering conventions of the geometric lemma.
`exists_kpBorelOrderedDoubleCosets` uses `closedSubgroupOrbitOrdering` and replaces
its representatives by the chosen permutation lifts. The resulting order has open
initial unions and the specified representatives project to the permutation matrices.

The construction supplies the orbit-order and compactness inputs of Bernstein and
Zelevinsky, *Induced representations of reductive p-adic groups I* (1977), §§1.9(e)
and 5.1, for the lifted parabolic used in Kazhdan and Patterson, *Metaplectic forms*
(1984), §I.2.
