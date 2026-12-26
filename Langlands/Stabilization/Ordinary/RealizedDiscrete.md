# One tensor for a tuple of projected tests

`DiscreteInduction.Coordinates.Fits.adelic` takes one tensor as input
and gives a tuple of projected tests on all global components. The
componentwise coverage in `RealizedLevels.CoverageStatement` allows the
input tensor to depend on the component. `RealizedLevels.Discrete` proves
how to assemble such inputs at a common discrete level while keeping the
joint infinite block intact.

## Separating components

The tuple of local labels at infinity determines the global index. Apply
`GlobalKGroup.oneToOne` with precisely the set of infinite places.
For an index `i`, `select` applies the projection onto this tuple of labels
in the joint test and acts by the identity on each finite factor. The
projection makes sense because `InfiniteData.Test` is a function of
the whole tuple of labels with values in the corresponding component
test spaces.

`eval_select` computes the result at the coordinates of a global component
`j` and an adelic point on it. On an elementary tensor, `Coordinates.eval_tprod`
expresses the value as a product. If `j = i` every factor is unchanged.
Otherwise the joint factor is zero. Extend this calculation by linearity.
Given `Fits` and a tuple with a preimage in each component separately,
`assemble` sums the selected preimages over the finite set of global
indices. Evaluation on component `j` keeps only its own summand. Linearity
of the level maps and adelic extensions gives the asserted tuple.

## Coverage and enlargement

A `CompatibleLevel` is a discrete level with `OutsideFits` for each of
its component levels, using the given transfer levels and the central
character of the system.

* `threshold` assumes `CoverageStatement`, `ArchFits` on all components
  and existence of one compatible discrete level. For any tuple in
  `AdelicDiscrete.Tests` it produces a finite set such that every
  compatible discrete level above that set with `Coordinates.Fits`
  realizes the tuple by one tensor. Choose norm-one preimages of the
  entries and take the union of their coverage thresholds. The equality
  of the component place sets with the discrete place set permits the
  use of `assemble`.
* `covers` applies `threshold` to the source of a system of
  `DiscreteInduction.Restrictions`. It assumes `CoverageStatement`,
  componentwise `ArchFits`, and that for each prescribed finite set
  some compatible source level in the system contains it. The restrictions
  supply the required `Fits` proofs. This gives `family.Covers`.
* `adelic_transition` assumes `EnlargementStatement`, two compatible
  discrete levels with `Fits`, nested place sets and goodness of every
  added finite place. Apply the enlargement statement with the matching
  central datum `matches_component` at each index to show that tensor
  extension leaves the projected tuple unchanged.

The results use the specified discrete levels. Constructing a cofinal
collection with the additional spherical data of `DiscreteSystem.Level`
is outside these implications.
