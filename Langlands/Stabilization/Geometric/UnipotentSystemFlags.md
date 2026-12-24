# A common added place for a simultaneous system

This construction applies the rearrangement of J. Arthur, *A stable
trace formula I. General expansions*, §10, pp. 139–140, to the return
from an enlargement by one finite place in the unipotent comparison.
It connects the separate local calculations to the two coefficient
conclusions of §7, Global Theorem 1, through `geometricGlobalTheoremOne_of`.

## Occurrences of a Levi datum

`IdentityAuxiliaries.OrbitData` uses the product and flag terms of a
level and its immediate auxiliary levels. `OrbitData.comparison` obtains
the comparison on these terms as follows.

* The numerical fibre counts and the Weyl orders determine the label
  equivalences and weights by `FibreCounts.labels`.
* At the added place, reindexing bounded classes preserves transfer rows.
  `LocalExtensions.atPlace` supplies the two expressions of (8.2) from a
  singleton model. Evaluation at the marked extension identifies the
  stable integral within each overgroup orbit.
* At the original places the common stable transfers of the chosen
  constant terms give `MatchesTerms`, including the omission rules.
* At the enlarged set, source membership in one simultaneous system
  allows the comparison of labels by their setting and extended index.
  The alternative for distinct presentations is `StableLeviLabel.Related`,
  obtained by comparisons on paired tests down the proper recursion.

## Passing to the whole system

`PlaceData.HasOrbits` requires these data outside the finite exceptions of
the group and its immediate auxiliaries. `HasOrbits.compatible` uses the
ordinary test data of `UnipotentSystemLevels` and the two membership
lemmas there for the enlarged source labels. `HasOrbits.exceptionalSet`
then applies the common-place rank induction, taking the finite union
needed for deeper auxiliaries. If there is no identity part to cover,
the family of levels may be empty and the original exceptions suffice.

`HeckeRealization.comparison` applies the two-branch argument of
`GeometricGlobalTheoremOne` to a member of the system. At a set containing
a finite place it uses the Hecke trace input there. Otherwise it obtains
elliptic inputs from the simultaneous system, uses the two descent inputs
at the original places, and supplies the exceptional set just constructed.
It transports the result back by equality of coefficient cases.

This is a conditional application. It requires the stated recursion,
extraction, induction and return results. The Hecke realization includes
the admissible trace data. The archimedean branch requires `PlaceData`
and `HasOrbits`, including the geometric identifications above and the
local hypotheses of the singleton model. Existence of all these inputs
for an arbitrary group is outside this construction. The argument
uses no independence assertion for purely archimedean admissible tests.
