# Central projection on every source component

`Langlands.Stabilization.Ordinary.HeightTuple` works in the namespace
`Langlands.Stabilization.Ordinary.RealizedLevels`. It combines the component
realizations of `RealizedLevels`, the domain identification of `RealizedDomains`
and the archimedean selectors of `RealizedDiscrete`. This gives the source space
for transfer when a row can involve more than one component of a K-group.

Let `G` be the K-group and let `Lv`, `ζ` be transfer levels and a central
character. Choose a central datum `A i` for every global component `i`.
`TupleLevel Lv ζ A V` consists of levels of all the `A i` with common set
of places `V`, containing all infinite places. At each component `OutsideFits`
identifies the outside subgroup with the one prescribed by `Lv`.

The following results use `C i : Comparison Lv ζ i (A i)` on every component.
These comparisons include the agreement of central data and archimedean levels,
and the fitting, coverage, enlargement and level existence statements of the
realization theory. In the namespace `TupleLevel` we obtain the following maps
and identities.

* `project C L` takes a transfer tensor at `V` to a tuple in
  `∀ i, (A i).project.range`. Its component `oneProjection` is `realize`
  followed by the level's adelic extension, using the equality of place sets.
* `geometric_zero` states that a tensor with zero projection has zero
  geometric realization on the whole height domain. For each component, use
  injectivity of adelic extension followed by `realize_domainEquiv` to
  obtain pointwise vanishing. By `G.onto`, every tuple of local labels is
  obtained from a global component.
* `project_transition` applies `adelic_transition` in each component.
  Extending by outside units to a larger compatible level preserves the
  projected tuple whenever the additional finite places are good.
* `threshold` starts from one compatible level. For each projected tuple it
  gives a finite set `E` such that every compatible level over a superset
  of `E` realizes that tuple. Lift each entry to a norm-one test and take
  the union of the finitely many thresholds given by `Comparison.threshold`.
  For each component choose one tensor giving its prescribed value at the
  new level. By `Discrete.eval_select` the selector for that component keeps
  its value and kills the others. This uses the joint infinite label. The
  lemma `oneProjection_select` passes this computation to the projected
  functions. Summing the selected tensors gives a single realization of
  the whole tuple (`assemble`).
