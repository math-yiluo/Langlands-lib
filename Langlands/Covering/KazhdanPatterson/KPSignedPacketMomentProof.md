# Extracting the signed discrete moments

`KPDiscreteWordSum.sub` forms a single sum over the disjoint union by
negating the second weights. `HasSum.sum` combines the two convergent sums,
and the pointwise maximum of the two bounds works on the union of their
supports. In `kpSignedPacketMoment` the map of disjoint unions is injective,
and on nonzero terms membership in its range reduces to the corresponding
condition on each side. The two sign identities therefore reduce the claim
to `KPDiscreteWordSum.moment`.

For that lemma keep the entire chosen index type and adjoin the nonzero
terms outside its image. The resulting map to the original index type is
injective and misses only zero terms. Hence `Function.Injective.hasSum_iff`
preserves every word sum. For a chosen term of weight zero replace its
system by the reference system and enlarge the bound by taking a maximum
with the norm of the reference trace. All chosen terms now match and each
auxiliary term differs somewhere. `kpDiscreteLineMoment` gives the conclusion.

For use with covering expansions, `TameDiscreteExpansion.wordSum` extends a
sum from the joint support to the whole ambient type by the same injective
reindexing. Each nonzero coefficient for an allowed test witnesses membership
in the joint support, so the original spectral bound suffices.
