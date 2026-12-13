# Split block similitudes

For a family of reversed partner block shapes equipped with `PartnerProjection`, `pointModel` realizes the block similitude group by a single selected matrix and its multiplier. The labels of the matrix are the block indices of the selected shape. `singletonCoordinates` places these two coordinates in `BlockCoordinates.Data Unit`. The support of a matrix and its inverse allows them to be packaged as a unit in the selected support algebra, giving the lifting property of `BlockPointModel`. Naturality is `splitPoints_entry` and `splitPoints_scalar`.

The diagonal inclusion through the upper subgroup equals the direct inclusion by functoriality of the support maps on test points. `diagonal_test` and `triangular_test` then follow from the projected subgroup image formulas. For `unitriangular_test`, the entries and multiplier of a point in the upper subgroup remain unchanged on passage to the larger support. The pointwise kernel test therefore uses precisely the diagonal entries and multiplier of its image.

`presentation` combines the first two tests with closedness of the support inclusions. The consequences of `BlockPresentation` apply, giving reductivity, a split fibrewise maximal torus and a relative Borel. The third test is the input to `BlockPointModel.radical` over a field with connected reductive ambient group and closed kernel inclusion.
