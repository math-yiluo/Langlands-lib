# Block presentations from points

`BlockPointModel d G` records multiplicative matrix and scalar coordinates for points of `G` on every test scheme. The coordinates commute with pullback, distinguish points, and vanish between different labels of `d` in each matrix. Every unit of the coordinate algebra whose value and inverse satisfy this support condition must come from a point.

The construction is derived from the matrix formulas of `BlockCoordinates` by the group-valued Yoneda lemma. Composing with `combine` gives a natural matrix representation on points. Its injectivity proves that `hom` is monic, and `exists_of_mem_levi` and the lifting hypothesis give the exact range of `hom`. Comparison with `GeneralLinear.isRepresentedBy_blockLevi` gives closedness.

`presentation` uses the diagonal and upper triangular tests on coordinates to identify the two closed subgroups required by `BlockPresentation`. In particular every diagonal point lifts through the block Levi since the regular weights are injective. For a subgroup of the triangular group, the condition that all diagonal entries and scalar factors equal one identifies the composite image with the pullback of the unitriangular subgroup. Over a field `radical` applies the resulting presentation to a connected reductive group.
