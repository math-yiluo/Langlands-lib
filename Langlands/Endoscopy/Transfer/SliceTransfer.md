# Transfer through semisimple slices with ordinary lower data

`Descent.SliceTransferStatement` is an internal reduction for local transfer
over a nonarchimedean local field of characteristic zero. It separates the
compactness needed for [source restriction](SliceRestriction.md) from the
remaining measure and geometric comparisons.

## Small classes and compact transport

For a matching problem $A$, `SmallSource A` means that given any neighborhood
$U$ of the source identity, for all rows sufficiently close to the auxiliary
identity every chosen rational source representative can be moved into $U$
by rational twisted conjugation. The conjugator may depend on the row and
representative. This condition concerns rational orbits, with no bound on
the location of the representatives themselves.

The first assertion applies to any branch $i$ of a semisimple descent chart
$D$ with `SliceCoordinates` $B$. If the lower problem on that branch satisfies
`SmallSource`, then `D.CompactTransport i B` holds. For each compact ambient
set there is one compact set modulo the neutral centralizer containing the
classes of all conjugators that move the prescribed slice representatives
into the ambient set, eventually along `D.filter`.

## Ordinary lower problems

The second assertion uses fields in universe zero. The fundamental lemma
premise is the `LieTrace` [ordinary Lie unit identity](../LieTrace/OrdinaryUnit.md)
`OrdinaryUnitStatement`. The `LieGlobal` [ordinary kernel comparison](../LieGlobal/OrdinaryKernel.md)
`OrdinaryKernelStatement` takes this unit identity as input. The eight
`Tempered` premises are `ExponentialRelativeFactorStatement`,
`ImageDescentStatement`, `GeometricChartStatement`, `SmallStableStatement`,
`StableDiscriminantStatement`, `OrdinaryCutoffStatement`,
`QuasiSplitRowsStatement` and `OrdinarySourceChartStatement`. Their roles
and the ordinary group data are described in
[OrdinaryTransferReduction](OrdinaryTransferReduction.md).

Under these premises any problem with `Exponential.OrdinaryGroupData`
satisfies both `Descent.AtIdentity` and `SmallSource`. For the global
conclusion on the local group, take `Descent.Parameters` with zero-dimensional
target parameter space. At each target parameter assume either that the
matching locus is eventually empty or that a chart as in
[SemisimpleDescent](SemisimpleDescent.md) exists with the following data.

* `D.Relative` compares the raw factors, including the chart weight on the
  lower side, by ratios on each branch.
* `D.TargetGeometry` supplies the auxiliary slice, small conjugator control,
  and class, character and neutral measure comparisons for
  [stable lifting](StableSlice.md).
* On every branch there are ordinary lower group data and slice coordinates
  satisfying `D.SliceMeasures`, including the comparison of rational
  component indices.

Then every source test has an auxiliary target test satisfying `Matches`
for the ambient datum on all rows. The ambient twist is unrestricted
within these hypotheses. Construction of the chart cover and verification
of the factor, measure and geometric hypotheses for specific data are
separate problems.
