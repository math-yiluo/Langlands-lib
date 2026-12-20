# Balanced product and the descended Lie point

`SectionTorsorTwist.range_eq` compares the maps from the old and new torsors
using their common cover, the product of the twisting torsor with the old
torsor. The second projection is surjective by base change. The balanced
product map is also surjective because pairing it with the first projection
identifies this cover with the product of the twisting torsor and the new
torsor. The descent equation identifies the maps to the target on the cover.
Taking ranges gives the claimed equality.

`actsOnQuotient` combines this calculation with `sectionTorsorTwist` for
any equivariant comparison with affine commutative section group and affine
acting group. `twistedCentralizerAction` applies it to the comparison from
`twistedCentralizerComparison`. Reductivity of the twisted group supplies
affineness and `twistedCentralizerStructure` provides the two properties of
the section group. This gives the object construction of Ngô §2.2 on all
orbits, with no regularity hypothesis on the Lie point.
