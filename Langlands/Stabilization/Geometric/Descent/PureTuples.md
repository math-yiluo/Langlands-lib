# Compatible representatives indexed by local tuples

`TupleSystem` records [pointed enumerations](PureFamily.md) of the
projected cohomology classes globally and locally. The global index
set is the product of the local sets. For each local index a chosen
global representative [restricts](PureRestriction.md) to the specified
local cocycle. Every other tuple with that index at the given place
gives a representative cohomologous there **in the cover** to the
chosen one. This stronger comparison is used for changes of frame.

`TupleSystem.nonempty` assumes local enumerations, the
[derived image principle](../DerivedImageRealPlacesStatement.md),
that the composite projection realizes the derived subgroup, and
existence of a global lift of every tuple up to cohomology in the cover.
The construction chooses one such lift for each tuple and uses the
constant cocycle at the base tuple. To locate any global cocycle,
restrict it at every place and read off the corresponding local indices.
Real detection gives equality of the global projected classes.
Conversely, equality of projected classes implies equality of each
local index by uniqueness in the local enumeration.

For each place send a local index to the tuple equal to the base
indices everywhere else. Replace the local representative by the
actual restriction of the global representative for that tuple.
The replacement keeps the enumeration since the two representatives
are cohomologous in the cover. The base tuple construction preserves
neutrality. At a finite place with a singleton index set, the chosen
tuple is always the global base. If all the local sets are finite
and the finite-place sets are subsingletons, `finite_tuples` proves
finiteness of the global product by injection into the product over
the infinite places.
