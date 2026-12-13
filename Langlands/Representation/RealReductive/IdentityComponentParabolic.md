# Constant terms on the identity component

The translated constant terms in `IsFullGroupCuspForm` also vanish on
the identity component. This gives the nilradical part of restriction
for the evaluation argument in Wallach, *Real Reductive Groups I*
(1988), §7.6.6, printed p. 257.

For a parabolic pair on the identity component, `ambientParabolicPair`
keeps its split subspace and its regular element. Both Lie algebras are
the same subspace of the ambient associative algebra, and the involution
is unchanged. Hence the root spaces, positive roots and nilradical agree.
The map on groups sends the generating exponentials of one nilradical
subgroup onto those of the other. The resulting continuous group
isomorphism `identityComponentNilradicalEquiv` is the inclusion on group
elements. Its inverse is continuous by the subspace topologies.

Push a given Haar measure along this isomorphism and apply the ambient
cusp condition with the same translating elements. Pulling back the
integrability assertion and integral gives
`IsFullGroupCuspForm.identityComponent_constantTerm`, with no measure
factor left over.
