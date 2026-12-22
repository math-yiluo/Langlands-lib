# Identifying a local face integral with a smaller local model

The ordinary splitting in Halleck-Dubé, Lemma 16.14 (16.2.2), p. 154,
uses local weighted orbital integrals in smaller groups. The following
comparison is a derived step for the standard normalization of §16.

`LocalLieFamily.FaceIso` identifies the group scheme of a face Levi with
the ambient group scheme of a second local family. It matches the
integral subgroups, the test lattices and the rational classes. The two
representatives of a class may differ by a rational element of the
smaller family's base Levi. `Heights` compares the ranges of the lifted
negative heights on the face and on the second model. It compares the
refining charts with the full set of charts in the second model.

Assume standard centralizer measures on both families, equality of the
relative subspaces in the common Euclidean space, and `Heights`. For
`FaceIso.term` the group isomorphism and its differential give a
`StandardChart` for every class. The first family induces standard
centralizer measures on its face by `faceMeasures_standard`. The change
of representative adds a constant to each height vertex, which cancels
when the initial vertex is subtracted. Orthogonal projection of the
common height range gives the two translated vertex sets. The canonical
isometry between the equal relative spaces preserves Euclidean volume.
The result follows by `LieDescentRow.Coordinates.integral`.

`FaceIso.value` sums the term comparison over the given bijection of
classes for any matching coefficients. It does not assert the existence
of an integral isomorphism or of a matching of the unprojected heights.
