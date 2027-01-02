# Restriction and central descent on one family of measured charts

`PacketTable.Orbital.Atlas.MeasuredRows.Incidence.OrderedJointStatement`
applies the two ordered coefficient calculations to a single packet row.
It is a derived criterion for the ordered comparison in AGIKMS,
arXiv:2410.13504v3, §5.4, pp. 102–103. The two uses of Levi comparison
correspond to (5.1) and Theorem 5.6 of Hiraga, *On functoriality of
Zelevinski involutions*, pp. 1638 and 1641–1642. The ordered target is
motivated by Xu, *On Mœglin’s parametrization of Arthur packets*,
Appendix A, (A.2), pp. 946–948.

Work over a characteristic zero nonarchimedean local field `F` in the
group universe. Fix a measured ambient row `M` of the atlas at the given
key and component, full measured Levi rows `L` on the ordered cuts `Y`,
their lines `I` and the [incidence](OrderedIncidence.md) `S`. Supply
[coordinates](OrderedPowers.md) for these lines. They include a based
normalization on the entire comparison relation and one central step for
each cut and Weyl occurrence. [Chart calibration](OrderedChartCalibration.md)
explains how to prepare a full Levi chart from pinning before this step.

Fix the three ambient presentations `X`, `U`, `V` once. For each cut,
`P` keeps the three Levi presentations from `T` and uses precisely these
ambient presentations. The two families of cuts have different purposes.

* On `Z` each Levi list is restricted to the [common regular
  rows](OrderedCommon.md). At every such row require the discriminant
  identifications on both sides, a [rational class
  transport](OrderedClassTransport.md), and measured extensions with
  `SameOrbit` for the source and for both entries of the transported
  target pair. [Row comparison](OrderedRowComparison.md) supplies the
  coefficient conditions in [restriction](OrderedRestriction.md).
* On the original `Y` retain the full Levi rows so that a row can enter
  after translation. Require `MeasuredAt` at the actual lifts and
  `Geometry` for the unweighted active slice correspondences.
  [Comparison at central powers](OrderedPowers.md) supplies the two
  coefficient partitions in [class descent](OrderedPartition.md).

The conclusion gives `Restriction` and `MeasuredDescent` on `Z`, and
`ClassDescent` and `WeightDescent` at every cut on `Y`. These are
existence predicates. Their simultaneous use with the fixed presentations
comes from the construction of the witnesses. This criterion assumes the
geometric and pinning data and does not assert their existence for an
arbitrary atlas.
