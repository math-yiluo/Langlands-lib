# Construction of the global K-group

`Langlands.Endoscopy.Global.globalKGroupExistence` proves
[`GlobalKGroupExistenceStatement`](GlobalKGroupExistence.md) by applying
[`PureFamily.global_of_local_inputs`](../../Stabilization/Geometric/Descent/PureProduct.md)
to the two local theorems described below.

The construction uses the simply connected derived group of $U$ itself,
with identity covering map. It indexes global components by tuples of local
classes. The finite and complex places contribute singleton factors. The
real-place cohomology theorem lifts the real entries simultaneously, and
the construction retains the full product of real indices. The neutral
tuple gives a component with group equal to $U$. Twisting preserves the
isomorphism property of the derived covers. Localization on indices is
projection from the tuple, and the comparison maps use the specified maps
of algebraic closures.

* [`localAlgebraicPointDensity`](../../Stabilization/Geometric/LocalAlgebraicPointDensityProof.md)
  is used in adjusting the local comparisons. At finite places these
  comparisons give the same transported levels as the reference component
  outside a finite set for each component. This permits the restricted
  product identifications for the whole family.
* [`unramifiedModel`](../../Stabilization/Geometric/UnramifiedModelProof.md)
  provides a reductive integral model at every unramified finite place.
  The localization isomorphism transports unramifiedness from the base
  change of $U$ to the local component. The
  [level construction](KGroupLevels.md) keeps a transported level when
  it already comes from a reductive model and chooses such a level whenever
  one exists. It therefore gives equality with the model's integral points
  even at unramified places outside the range of a chosen arithmetic model.
