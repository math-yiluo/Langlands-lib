# Testing the nonstandard comparison on exponential extensions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.6 (4)–(5) and the theorem on pp. 698–699, compare
unipotent coefficients via the tensor product of local nilpotent
transports. VII.9.1 (1)–(2), p. 923, describes the passage between
the Lie algebra and the group. `NonstandardComparisonStatement`
gives a criterion for the tensor comparison in fixed Haar coordinates.

At each place in $V$, `Comparison` supplies a local nonstandard triple,
two Haar measures and `Local.Data` for the matching orbital integrals,
including coverage and convergence. `LocalConditions` assumes the
existence of matching tests in both directions and a pair of nilpotent
parameters with common value on each matching row. The local spaces
are the nilpotently supported subspaces of the algebraic duals of
the orbital quotients. `Identifies` requires the local isomorphisms
to preserve evaluation on matching tests.

On both sides assume `Chart.GermConditions` for the coefficient at
the stable identity classes. On the first side assume that the slices
of the descended form factor through fixed finite-dimensional spaces
of local quotient functionals as in `FiniteSlices`. Then the family
of local isomorphisms and the first representing tensor are unique
and exist. The following conditions are equivalent.

* `Correspond` holds, meaning that the product of the isomorphisms
  carries a tensor realizing the first coefficient to one realizing
  the second.
* `EqualOnMatches` holds, meaning that the coefficient evaluations
  agree on all group extensions of placewise matching Lie tests.

Either condition gives existence and uniqueness of the second tensor
and the finite slice condition on that side. This criterion allows
arbitrary families of local triples. Application to VI.5.6 still
requires localization of a single global triple, the geometric
hypotheses above and the equality on matching tests.
