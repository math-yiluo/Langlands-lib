# Ordinary tests and orbital families over a number field

Arthur, *A stable trace formula I*, §1, pp. 13–14, and §4, pp. 61–62,
uses finite products of local groups and adelic tests extended by units.
Here `PlaceTests F` supplies the local groups, levels and central data of
[LocalTests](LocalTests.md) at every place. These spaces are taken before
restriction to a height domain.

`blocks V` contains `none` for the entire product at infinity and one
`some p` for each finite place in \(V\). Thus the convention automatically
adjoins all infinite places. `A.At V` is the finite tensor product with
one [joint smooth space](JointTests.md) at `none` and the local spaces
at the finite places. `A.pureAt V` first multiplies the archimedean
factors and then takes the tensor product over these blocks.

At a `Good` finite place there is a single component and an open
hyperspecial level, and the central character is trivial where the centre
meets that level. `A.unit_spec` identifies the reference test with the
inverse-equivariant unit supported on the central translates of the level.
`A.Test E` is the restricted tensor product with exceptional blocks
`blocks E`. When the data are good outside \(E\), each transition
inserts the indicated units. The placeholder zero at infinity and at bad
places is never inserted, since every stage already contains these blocks.

`Source` and `Target` provide ordinary and stable orbital measures and
convergence data. Their `GoodOutside` conditions include volume one for
the levels outside \(E\). Each yields an [orbital family](OrbitalTensor.md)
with the [joint orbital forms](JointOrbital.md) at infinity. The underlying
test spaces and extension by units are fixed before these measures are
chosen.
