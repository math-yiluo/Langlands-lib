# Stable transfer with empty lift sets

`absentTransfer` keeps the active set, the supplied groups and the weight
factors. In `absentOrbits` all lift sets are empty, so the disjoint union of
orbits is empty, as is the product of copies and components. The required
equivalence is the equivalence of empty types. The assertions at a lift
are vacuous.

`awayLabels` takes as indices the labels transferring away from the given
class, with a universe lift. Its fibre over that class is empty. For the
chosen matching test the stable row is supported in the range of the
inclusion. `awayRow` restricts the row along this embedding, then uses
`Finsupp.embDomain_comapDomain` and `Finsupp.embDomain_eq_mapDomain` to
recover it by pushforward. No value or scalar is evaluated on a lift.
