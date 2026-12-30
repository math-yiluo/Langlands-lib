# Simultaneous coverage for ordinary transfer tests

The maps `RealizedComparison.sourceLevel` and `targetLevel` realize
ordinary tensors through the geometric Hecke spaces, followed by
`RealizedComparison.component`. They take values in the projected
test spaces of the corresponding central data.

## Assumptions and maps

Fix ordinary transfer data over a number field. On each side the
comparison uses a matching central datum and agreement of the
archimedean compact subgroups (`RealizedLevels.Matches` and `ArchFits`).
These hypotheses are imposed on the component under consideration.
The auxiliary side uses the designated component of the auxiliary
group and its own central character. There is no assumption that
the auxiliary global index type is a singleton.

`comparison` assembles the four component results
`RealizedLevels.fitsStatement`, `coverage`, `enlargement` and `levels`.
The geometric maps of `RealizedComparison` use the smoothness,
compact support and lifting theorems for the product of the joint
infinite block with the finite factors. `sourceLevel_eq` and
`targetLevel_eq` identify the composites with `RealizedLevels.realize`
and `RealizedLevels.Target.realize` by the component formulas.
In particular they land in the indicated projected spaces before
any choices of representatives of central projections.

`component_enlargeHeight` proves equality in the larger projected
space for the geometric and spectral enlargement maps. The outside
groups must have the prescribed factors, the smaller set must
contain the infinite places and all added finite places must be
good. `OutsideFits.enlarges` gives the spectral enlargement.
Injectivity of adelic extension and `adelic_enlargeHeight` give the
equality. The common section is preserved by `lift_enlargeHeight`.

## Covering norm-one tests

For any finite exceptional set $E$, `source_covers` and `target_covers`
cover an arbitrary finite family of norm-one tests on their respective
sides. For each family the conclusion gives one compatible level $L$
containing both $E$ and the exceptional set of the transfer datum.
For every family member $f$ there is a $g$ in the range of the
realization at $L$ such that
\[
  A.\mathrm{project}(f) = (L.\mathrm{adelic}(g)).\mathrm{val}.
\]
In particular, a family indexed by `Unit` covers any single test.
Goodness and integrality outside the transfer exceptional set supply
the compatible levels at every larger set of places. The finite
coverage lemmas take the union of individual coverage thresholds.
The target argument converts goodness to the auxiliary level model
using `Target.good_iff`.

`common_coverage` applies `RealizedLevels.Common.covers_finite` with
the two comparisons. This gives a pair of levels with the same places,
the required outside groups and explicit tensor preimages on both sides.
The equality of the two descriptions of each realization transports the
result to `sourceLevel` and `targetLevel`.

## Discrete systems

For a discrete system the matching central data come from its components.
Assuming agreement of the archimedean compact subgroups on each component,
`discreteFits` realizes tensors at every discrete level.
`discrete_coverage` uses `RealizedLevels.Discrete.source_covers_finite`
to put a finite family of projected tuples at a single compatible
refinement of any specified initial level, retaining its spherical and
torus data. For each tuple a single tensor supplies all components.
`RealizedLevels.geometric_atLevel` identifies their reassembly with
the geometric source function on the full height domain.
