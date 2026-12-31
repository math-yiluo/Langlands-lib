# A degree truncation at the full adelic level

A `DegreeCut` for a restricted family of orbits specifies local geometric
integrality tests and an acceptance predicate on the adelic cosets at full
integral level. Acceptance is invariant under Frobenius and under the subgroup
of degree zero. The degree map is surjective and its fibres are cosets of this
subgroup. The centralizer embedding commutes with Frobenius.

`geometric` takes the conjunction of the simultaneous lattice test from
`GeometricIntegralTest` and the acceptance predicate. Principal elements have
degree zero, so they preserve this conjunction. If Frobenius acts bijectively
on principal elements and on the full cosets, every degree-zero twist acts on
the same geometric groupoid by the construction in `GeometricTruncation`.

For a tuple $c$ of orbit representatives, `hits` is the image under the degree
map of the translations for which the projected representative is accepted.
The projection from the fixed to the full level commutes with translation.
Two translations of the same degree differ by an element of degree zero,
so either both translates are accepted or neither is. This proves `shift`,
which makes `RestrictedOrbits.truncation` applicable to each twist. The
geometric cut pulls back to its integral and acceptance tests by the local
pullback formula and the definition of acceptance at the fixed level.

To form an orbit table, assume that on each matching tuple the local
stabilizers lie in the chosen compact subgroups, agree with them off a finite
set, and have nonzero relative index on this set. `RestrictedLevels` gives
the corresponding containment and nonzero index for the product level.
With the fixedness and finiteness hypotheses of `FrobeniusTruncation`, this
gives `table`. For finite orbit and degree indexing, `tableEquiv` applies
`GeometricFixedCosets` to identify the groupoid of this table with the fixed
structures of the twisted endofunctor of the common geometric groupoid.
