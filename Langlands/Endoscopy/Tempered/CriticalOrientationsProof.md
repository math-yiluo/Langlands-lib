# Passing from the diagram to the two orientations

`CriticalRow.paired_mult` verifies the support predicate for a regular
singleton or `Single`. In both cases `Signs.Pattern` gives an index of
multiplicity two. Cardinality one identifies every index with it.

In `criticalOrientations`, `Cover.here` and `Cover.mem` put both sites
in the cover. Rewrite `P.model` at order two. The split and quadratic
cases supply `ClassicalGLTwist` with their given coordinates, lifts and
action. The even orthogonal constructor has order one.

The datum of `SimpleSites.family` retains the actual subgroup and
element of the representative. Reuse its global coefficient data with
the cocycle condition for the common reference cocycle. Apply
`Coefficient.outerFinite` to `P.cartan` to obtain finiteness of each
outer group. In the nonunitary case `criticalSimple` now applies with
the two centre inclusions. In the unitary case apply
`CriticalTrace.swapsOfSquare` twice with the same ambient coordinates.

Finally `double` makes `predict` equal to extension by zero from the
cover, by checking membership of each site. Apply `criticalPairing`
to the tests of `atExpansion`. The tests of `onSupport` differ only
on the complement, where `chosen` replaces the condition by `True`.
Thus the conclusion uses exactly the two selected regroupings on the
given expansion.
