# Removing a place with a positive matching pair

`KPTracePlace.RemovePositivePlaceStatement` applies to a normalized summable
comparison on a finite family indexed by `Option V`. If the place at `none`
has a positive matching pair, some original index gives a singleton comparison
on the places indexed by `V`. No central character compatibility between the
initial covering terms is assumed.

`Comparison.single` first applies `scalarProjection`. The resulting comparison
on compatible terms still holds for all matching tests. It has finitely many
terms, all discrete. For each place take the range of their trace functions on
star tests. The multiplicity of a tuple in these ranges is the cardinality of
its fibre. The range norm theorem for compatible discrete terms supplies the
norm hypothesis of `kpTraceProductIsolation` and excludes an identically zero
linear trace on star tests. Isolation leaves a single fibre of size one, so a
single original index realizes the whole product identity for every matching
tuple. At each place its trace has the same norm as the linear trace on star
tests.

`removePositivePlace` substitutes the positive pair at the distinguished place
and star tests with nonzero linear traces elsewhere. Taking norms and cancelling
the latter factors gives equality of norms on the positive pair itself. The two
values are nonnegative real numbers and the linear one is strictly positive.
Hence they agree and can be cancelled in the identity for arbitrary matching
tests at the remaining places.
