# Harish-Chandra spaces under equivalences of linear realizations

`HilbertRepresentation.comap` is the pullback of a jointly continuous Hilbert
action along a continuous homomorphism, on the same Hilbert space. For a
surjective homomorphism the original action and its pullback have the same
closed invariant subspaces, so their topological irreducibility conditions agree.

Suppose a topological group equivalence identifies two linear realizations in
one real algebra. The resulting equivalence of real Lie algebras identifies
their exponential maps. The difference quotients defining each derivative
therefore agree, and induction gives equality of the iterated derivatives along
corresponding words. Every direction occurs on both sides, and continuity of
each differentiated orbit is preserved by composition with the equivalence or
its inverse. This proves `RealReductiveGroup.smoothVectorsFrechet_comap`.

If the involutions also agree, the maximal compact subgroups correspond. The
compact orbit of each vector then has the same span before and after pullback.
Intersecting the smooth and compact-finite subspaces gives
`RealReductiveGroup.harishChandraSpace_comap`. This comparison matches the
carriers used for the differentiated actions in Harish-Chandra modules.
