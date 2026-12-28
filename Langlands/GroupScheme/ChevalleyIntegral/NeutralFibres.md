# Change of base and field coordinates of a neutral realization

Suppose that `M` is a `NeutralRepresentation` for a set of Chevalley data
and a base ring. `M.rep` denotes the given homomorphism into GL, regarded as a
matrix representation. `immersion` follows by composing the two immersions in
the factorization of the homomorphism.

`M.extend S` equips the pullback to an arbitrary algebra `S` with the same
kind of structure. Reductivity is preserved by `IsReductive.baseChange`.
Pulling back the factorization preserves affineness of the intermediate group,
the open immersion and the closed subgroup. The final isomorphism with GL over
`S` is included in the closed subgroup map. For a field algebra over `S`, use
the original field isomorphism for the composite algebra structure, followed
by the inverse of `Descent.pullbackComparison`. The compatibility with the
field representation is exactly the original compatibility after applying
`MatrixRepresentation.pullAlong_comp`.

The module also gives the induced equivalences `M.points` and `M.tangents`
from each field Chevalley group to the corresponding coefficient points and
tangents of `M.N`. They use postcomposition by the field isomorphism and
the equivalences in `Lie.BaseChange`. The equivalence
[`Lie.targetEquiv`](../Rational/CrossTorusLieTransport.md) restricts
postcomposition on dual-number points to the identity kernel. The inverse
comes from the inverse group isomorphism. `points_matrix` and `tangents_matrix` compute
both equivalences in matrices using the pullback identities of
`MatrixRepresentation.Pullback` and the defining square of the field
isomorphism.
