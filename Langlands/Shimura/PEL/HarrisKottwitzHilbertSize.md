# The size of an irreducible Harris Hilbert realization

`IsTopologicallyIrreducible.small_hilbertSpace` uses a nonzero vector `v` to
form the bounded functional `ℓ = ⟪v, ·⟫`. The common kernel of the maps
`ℓ ∘ π(g)` is a closed invariant subspace. Evaluating at the identity shows
that it excludes `v`, so topological irreducibility forces the kernel to be
zero. Thus the orbit coefficient map into all complex functions on the group
is injective. For a group that fits in `Type`, the Hilbert space also fits in
`Type` by `small_of_injective`.

`RealRepresentation.realizeOn` pulls back the additive group, norm, complex
scalar multiplication and inner product along an equivalence of types.
Completeness transfers along the resulting linear isometry. The construction
then applies `RealRepresentation.transportIsometry` to transport the full
real action and its differentiated compact-finite part. This gives a
universe change of Hilbert realizations for Harris's real representations
and applies in particular to `Shrink` and `ULift`.
