# Representable equivalence relations on schemes

`SchemeEquivalenceRelation` consists of a chart scheme, a relation scheme
and the two projections. Their pair is a monomorphism. The relations on
scheme-valued points are reflexive, symmetric and transitive. `Related a b`
means that the two maps from the test scheme are the images of a common
map to the relation scheme.

The underlying relation of `EtaleEquivalenceRelation` supplies these fields
by forgetting the étaleness of the projections. The general interface
allows Čech relations of affine faithfully flat covers in the section
descent argument. This uses the same all-test interpretation as the
monomorphism and equivalence conditions in
`FiniteLocallyFreeEquivalenceRelationStatements`, which formalizes the
relations in the Stacks Project, Groupoids, Proposition 39.23.9 (Tag 03BM).
