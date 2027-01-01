# One scalar on a common ordered row

`PacketTable.Orbital.OrderedRowComparisonStatement` supplies the two
coefficient conditions of [OrderedRestriction](OrderedRestriction.md).
The virtual transfer in AGIKMS, arXiv:2410.13504v3, §5.4, pp. 102–103,
motivates the ordered comparison. The calculation uses the Levi
normalization of Hiraga, *On functoriality of Zelevinski involutions*,
§5, p. 1638, (5.1), in the [measured coordinates](OrderedCoefficients.md).

Work over a characteristic zero nonarchimedean local field in the group
universe. Use the [full measured Levi rows](AubertMeasuredLevis.md)
$L$ and the [common subfamily](OrderedCommon.md) for a source Levi
inclusion and an auxiliary target Levi inclusion. On the ambient datum
$m$, take the raw class comparisons `SourceOrbits` and `ProductTarget`.
In the [measured atlas](AubertMeasuredRows.md) these are `source` and
`diagonal`, and $m$ is the already adjusted `rowDatum`.

`Datum.Based` records how the actual Levi entry was built. Its only
constructor takes a provisional datum with [pinning coordinates](OrderedPinning.md)
on a relation and produces its adjustment by the single
[calibration](OrderedCalibration.md) of that relation. The index in this
application is `Along` for the two inclusions. Thus the entry of
`Ordered.leviRows` built with this relation qualifies directly. Keeping
the construction outside the quantifier on rows fixes the absolute
normalization on the full chart before restricting it.

For one common parameter, use the exact `lower` and `upper` lifts. Take
arbitrary measured presentations at these rows satisfying the individual
source and joint product discriminant identifications on each side.
Take a bijection $e$ of the source lists with rational conjugacies of the
included representatives, and any bijection $q$ of the joint lists.
Write $k_L,k_G$ for the two class scales divided by the respective target
moving multipliers. Then `RestrictionFactors` holds with $c=k_L/k_G$.
For each ordered pair the Levi product coefficient equals $c$ times the
ambient product coefficient at its image by $q$. These formulas keep the
raw Levi entry unchanged. No second tensor correction or component index
is inserted.

Conjugacies on the target and the three `SameOrbit` measure comparisons
are separate geometric conditions when applying `OrderedRestriction`.
The scalar does not depend on the target permutation. Each product list
has constant normalized coefficient. The scalar remains defined if the
source is empty.
