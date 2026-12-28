# Recombining projections of regular stable classes

The stable products in Arthur, *A stable trace formula III*, §3,
pp. 39–41, involve independent local evaluations. To compare them
with regular stable sums on the central height domain one must
determine when the local indices arise from a single global index.
The following is a criterion for a group with one component.

Let \(t_v\) be a regular stable class on \(V\) for each \(v\in V\).
Use the projection of \(t_v\) at \(v\), retaining its full set of
ordinary local orbits. `MeetsHeight` asks for one point in the central
height domain whose coordinates occur in these projections.
Suppose \(V\) contains every infinite place and the global component
index is a subsingleton. Then `recombine_iff` says that `MeetsHeight`
is necessary and sufficient for a **unique** regular stable class with
exactly the given projections. `recombine` constructs the class.

The key local assertion `local_complete` applies also with multiple
components. Replace one coordinate of a member of a stable class
by a stably related point from an ordinary class in the same local
component. The local heights modulo the centre agree, so the new
tuple still lies in the domain. `assemble_ordinary` supplies an
ordinary class containing it. Completeness of the original stable
class places this orbit in that class. In the single-component case
the component condition is automatic by surjectivity of the map of
global indices onto tuples of local indices. Thus two projections
with a common point agree by applying local completeness in both
directions.

`mixedOrbits` consists of the ordinary classes whose projections are
among the specified ones at all places. This set injects into the
finite product of the local projection sets. A witness to `MeetsHeight`
produces a member by ordinary assembly. Regularity and stable
relatedness follow coordinate by coordinate. Local completeness at
each place proves completeness of this finite set in the
single-component case. Its projections meet the specified ones and
hence equal them.

Finally, for any number of components, an ordinary class belongs to
a regular stable class if its projections occur there at all places.
Indeed, apply regular assembly to a representative of the ordinary
class and use uniqueness of its orbit. Consequently the projections
determine the stable class, as proved in `eq_of_factors`. Necessity
of the height condition follows by taking a representative in the
recombined class.
