# Assembling and isolating tensors with complex power factors

Over a totally complex field, `KPSectionAuxiliaries.Assembled` prescribes
one pair at the distinguished finite place, the given auxiliary family
at the remaining finite places, and the complex factors of index $j$ with
radii `kpSectionDetectionRadius` at infinity. `exists_assembled` uses
finite replacement followed by extension at infinity. For a distinguished
pair satisfying `LocalTest`, `Assembled.factors` proves the restricted
tensor hypotheses from the local tests and the unit tail.

`kpSection_linearPower_scalar` shows that the initial complex linear
factor is invariant under scalar $n$th roots of unity. The complex model
carries such a scalar to one of absolute value one, so its matrix is
unitary. The weighted radial cutoff is left invariant under these matrices.
`Assembled.scalar_invariant` combines this with the finite invariances,
assuming the same property at the distinguished place.

Given a rational element with regular semisimple $n$th power and a third
finite place distinct from the distinguished and cuspidal places,
`isolate` produces an auxiliary family giving `KPSectionIsolatedPair` for
every assembly of index zero with the given distinguished pair. First
assemble the original factors, then choose the cut from
`exists_kpSectionTensorIsolation`. Apply the cut to the auxiliary family
at the third place. The assembly equalities identify the replacement
with removal of the complement on both sides. This yields simultaneous
isolation at the initial index while leaving the auxiliary family available
for the smoothing argument in Theorem 19 of Flicker and Kazhdan,
*Metaplectic correspondence*.
