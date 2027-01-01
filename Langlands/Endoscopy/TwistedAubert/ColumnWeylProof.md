# Weyl data for an ordered cuspidal induction

`Langlands.Endoscopy.TwistedAubert.columnWeyl` proves
[`ColumnWeylStatement`](ColumnWeylStatement.md), the geometric comparison
modeled on AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups*, §4.3, proof of Lemma 4.1.4. It constructs Weyl data
for the given complex and the prescribed number of pairs. The argument
allows any number of fixed middle columns with pairwise distinct cuspidal
labels.

`weylData_of_placements` in [ProperPlacements](ProperPlacements.md) reduces
the construction to support exchange at nonempty stable cuts and a comparison
of twisted factors on the fixed whole cells arising from positive placements.
The empty cut has its own flag. The formula for the positions of the paired
columns gives `OutsideIn`, and the equivalences after rank transport give
`PairedBy`.

## The parabolic and support exchange

The proof first obtains `HasCoarseKernel`. This means there is a symmetric
coarser parabolic isolating each paired column such that, if a section
vanishes on the parabolic, its transform vanishes at the identity.
When the middle list is nonempty, `coarse_kernel` in
[CentralGrouping](CentralGrouping.md) groups that list into one block.
With no middle columns the pairing reverses the list, so
`coarseKernel_of_reversal` in [FlatTruncation](FlatTruncation.md) uses the
original parabolic.

For exchange the proof applies `properExchange_of_outsideIn` in
[ProperColumnExchange](ProperColumnExchange.md), using the fixed nonzero
Whittaker functional. With at most one fixed column the direct reversal
argument suffices. For several fixed columns, a nonvanishing overlap
forces alignment of the outer columns by the coarse parabolic test.
Restriction to opposite Levi factors gives equality of row contents after
applying the pairing to the labels. Cancelling the contributions of the
aligned columns leaves the fixed labels. Their injectivity identifies the
row of each remaining column, as in [AlignedRows](AlignedRows.md).
This step permits repetitions among the labels of the outer columns.

## Comparison at a fixed cell

Choose a self-dual Haar measure for the given character by
`RankinSelberg.HighlyRamified.nonempty_selfDualHaar`.
`hasRowCharts` in [OrbitalCharts](OrbitalCharts.md) identifies each whole
induced grade with the induction sorted by its rows. The orbital integral
computes the corresponding Levi evaluation up to a common nonzero scalar.
`sortedIntegrals_of_charts` in [ChartComparison](ChartComparison.md)
combines this formula with the coarse kernel. Simultaneous truncations of
a section and its transform in the support step give the operator identity
at the identity element by passage to limits on a finite-dimensional fixed
space. Compact translation gives the identity on the compact models for
every convergent standard integral along the row direction.

Finally `placementComparisons_of_integrals` in
[PlacementIntegral](PlacementIntegral.md) recovers a reflected row
assignment at each fixed whole cell. Its direction separates the inversions.
The identity on convergent integrals extends to normalized values by the
polynomial numerator argument in [IntegralLine](IntegralLine.md).
The comparison along the punctured line in [NormalizedLine](NormalizedLine.md)
then gives common twisted factors at zero. Transport through the two
charts gives the required comparison for the actual induced grade and the
original operator. Together with exchange this supplies the two inputs to
`weylData_of_placements`.
