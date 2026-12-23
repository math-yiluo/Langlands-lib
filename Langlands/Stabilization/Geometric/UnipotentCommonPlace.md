# One extra finite place for a family of auxiliary groups

`PlaceFamily.common` combines local exceptions through the induction
of J. Arthur, *A stable trace formula III. Proof of the main theorems*,
§1, (1.4)–(1.5). The application is the return from an enlarged set
after the coefficient comparison of §9, pp. 130–131. The original $V$
is fixed throughout.

For each original case and part in a `PlaceFamily`, fix the Levi family
and the proper auxiliary groups before choosing the new place. At this
case `PlaceExceptions.bad` includes the finite places already in $V$,
the ambient exceptions, those of each proper Levi, and those for the
transfer to each proper representative. These lists can vary from group
to group. They must include all exclusions needed for the given data,
including any fundamental lemma exceptions at the added place. A
`PlaceLevel` is required at every place outside this local union.

`Good` requires avoidance of the union at each group reached by
successive proper auxiliary choices. Given a strict upper bound on the
induction rank, argue by induction on the bound. Zero is impossible.
At a successor, the decrease in `CoefficientRecursionStatement` permits
the smaller bound for every proper auxiliary, including the passage to
the quasi-split inner form at equal derived dimension. Adjoin the finite
union of their exceptional sets to the local union. In particular no
finiteness assumption on the entire collection of cases is needed.

`Compatible` asks for the ordinary calculation on tests at each level
and the comparisons of `UnipotentFlagComparison` between a group and its
immediate auxiliaries where their levels are all defined. For a good
place, `Compatible.goodPlace` uses the levels at all members where
`Good` holds. They cover the initial case by uniqueness of the identity
part, and the recursive condition ensures closure. `PlaceLevel.inputs`
and `Comparison.transport` supply the two calculations. Consequently
`Compatible.exceptionalSet` gives the exceptional-set clause of
`GeometricGlobalTheoremOneStatement`. This constructs the common set
from local lists and compatible data. It does not derive the required
local inputs from the inheritance of Assumption 5.2 alone.
