# Norm association in the matrix factors of a split chart

`geometricMatrixCoordinate` sends a geometric point to an invertible matrix by evaluating
its geometric chart at one embedding. Its underlying matrix is `pointMatrices`.

Suppose the ordered norm of an extension point is geometrically conjugate to a base point.
At each upper place, the cyclic norm lemma supplies a rational matrix associated with the
extension coordinate. Applying the place embedding to that rational matrix and to the chosen
base coordinate gives conjugate matrices. This uses the compatibility of the geometric chart
with coefficient extension from the base chart and with the tensor product of the place and
unramified extension embeddings. An invertible intertwiner descends to the completed place
field by `exists_units_intertwiner_of_map`. Conjugating the rational cyclic norm associate by
that intertwiner proves the norm association with the chosen base coordinate.
