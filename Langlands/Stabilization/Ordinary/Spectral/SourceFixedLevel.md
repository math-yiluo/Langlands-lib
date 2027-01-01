# Transfer tensors at the original projected level

The product argument in Arthur, *A stable trace formula III. Proof of
the main theorems*, §5, pp. 71–73, starts at a fixed set of places before
adjoining an auxiliary place. Here is a fixed-level comparison for the
projected discrete tests of a global K-group. Assume `TensorLevels`,
namely the prescribed archimedean compatibility at each global component,
integrality and good local units away from a finite set.

`TensorLevels.atLevel_surjective` states that the transfer tensor space at
$L.V$ maps onto $L.\mathrm{Tests}$ by the restriction `atLevel` for every
discrete level $L$ with the indicated `Fits` witness. That witness is
available from the archimedean compatibility by `fits` and `fitsStatement`.
No assumption on the outside subgroups of $L$ is needed beyond those of a
discrete level.

* For a test $f$ at $L$, `Discrete.threshold` and `TensorLevels.cofinal`
  give a compatible refinement $M$ where a tensor realizes the adelic
  extension of $f$.
* On each component, insert the coordinates of an old height-domain
  point into the adeles, setting every other coordinate to the identity.
  The outside unit takes the value one there. Thus `adelic_levelInclusion`
  recovers the original test value. The same inserted point is also an
  insertion from $M$, so the larger tensor evaluates to this value.
* `Coordinates.specialize` gives a tensor at the smaller set of places
  with all these values. For a pure tensor split the product into the old
  blocks and the extra blocks. The latter are finite and contribute a
  scalar by evaluation at the identity. Extend by tensor induction.
  `Fits.restrict_component` applies this argument to a single component.
  Finally `Discrete.assemble` uses the joint archimedean labels to combine
  the component tensors, and injectivity of adelic extension gives equality
  at $L$.

`TensorLevels.heightEquiv` identifies the projected test space linearly
with the geometric Hecke space of `RealizedComparison.model` at $L.V$.
Its underlying function is `DiscreteDomain.geometric`. The preceding
surjectivity and `geometric_atLevel` give membership. Each `localPoint`
map is onto by the component domain equivalence and transport along the
equality of sets of places, giving injectivity of `geometric`. Surjectivity
follows from `RealizedComparison.toHeight_surjective`. On a transfer
tensor, `heightEquiv_atLevel` gives precisely the map `toHeight`.
