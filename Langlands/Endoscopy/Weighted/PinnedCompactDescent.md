# Compact descent with the ambient prime bound

Waldspurger, *A propos du lemme fondamental pondéré tordu*, §§5.1–5.4,
pp. 147–154, passes from a compact element to the centralizer of its
torsion part and uses the resulting Lie parameter to count rational
classes. This module combines the geometric matching test, the choice
of integral representative and the construction of the descended Levi
at the same argument of the original row.

## Reference data

`PinnedLevi.ReferenceRoots` asks for the root norm table and an
identification, over the inertia fixed field, of the reference torus
with the pinning torus compatible with the maps into the Levi.
The norm table comes from *L'endoscopie tordue n'est pas si tordue*,
May 2006 manuscript, §3.3, p. 27. The closed Levi inclusion is a
monomorphism, so `mapsCenter_of_norms` gives the center condition in
`Reference`. Hence `correctionOfRoots` can choose a correction of the
origin given the pinned origin statement.

For an already corrected geometric target, `Charts` records the
pinnings, Lie and reference coordinates, centralizer identifications
for the possible rational bases, original Borel comparison, parabolic
lift and chamber choices. It also requires the two quasi-split
conditions, agreement of the twist and projection and the regularity
test on the reference coordinates. In `compact_descent` such charts
are required for every integral representative and unramified diagram
arising from the given argument.

## Alternatives

`GeometricTarget.compact_descent` uses the Jordan, Weyl–Lang, removal,
existence, unramified diagram, Levi realization, geometric alignment,
unramified coordinates, matching classes and common classes statements.
It takes the root norms, pinning and fixed regular direction, Jordan
coordinates, geometric row tests, charts and compactness as inputs.

* An empty geometric matching locus gives an empty original locus by
  `locus`. There are then no representatives and both the coefficient
  and transferred sum vanish.
* Otherwise a geometric pair gives a diagram by `Row.test`. The
  target's regularity supplies the regular fibre. `bounds_of_norms`
  deduces both group bounds from the ambient twisted Levi model,
  using the dimension and rank comparisons for the tests of the
  May 2006 manuscript, §4.3 (3), p. 48. Applying `compact` now
  either gives the same vanishing conclusion or produces a Jordan
  decomposition with a nonempty diagram locus at the torsion part.
  In this last case `RamifiedClass` can hold, meaning that at each
  rational conjugate in the geometric class some centralizer lacks
  a model. The other alternative supplies an integral representative
  and an unramified diagram there.

For the integral alternative, choose the charts at that representative
and apply `exists_descent`. The resulting `Integral` keeps the
representative change, diagram and charts together with the original
face, integral position, row model and locus equality of `Descent`.
The same Levi bound extends its surviving twists to a `Full` family
of rational representatives. This gives access to the full matching
pairs and their comparison with surviving fibres in `FullMatchingPairs`.
