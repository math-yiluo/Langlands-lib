# Scalar reductions along varying étale torsors

`etaleAssociatedVaryingSystem_isPowerCokernelSystem` transfers scalar-power
cokernel transitions from a diagram of modules to its associated sheaves on
varying finite geometric torsors. The groups may change with the index. The
transition at a pair of indices uses the existing comparison of the two covers.
`etaleAssociatedVaryingSystemScalarCokernelIso` identifies the scalar cokernel
with the coarse sheaf, and its projection equation recovers the actual
transition.

The proof reflects the module cokernel through the functor that forgets the
source group action. The associated sheaf functor preserves this cokernel by
finite colimit preservation. It preserves scalars on maps because both the
constant sheaf functor and pullback to products with the cover preserve them,
and the inclusion of invariant sections is monic. The comparison isomorphism
then identifies the resulting cokernel map with the sheaf transition.

Each level also has the underlying module as its locally constant value.
The tautological lift over the surjective torsor gives the slice
trivialization. These constructions use the cover comparison in
`VaryingCoverInverse`, exact association in `EtaleExact`, and the geometric
splitting in `TrivializationProof`.
