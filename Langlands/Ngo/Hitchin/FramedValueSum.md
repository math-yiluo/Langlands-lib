# Summing local values on one split cameral fibre

`FramedFibre.value_sum` applies to a one-dimensional Noetherian fibre with
an equivariant normalization and `FramedFibre.Coordinates`. It produces a
finite set of points on the geometric base curve. On every finite set
containing it, any assignment satisfying `IsValue` sums to the equivariant
normalization defect.

The map from the fibre to the splitting cover is finite by its Cartesian
description. The cover itself is a smooth curve over the field and is
Noetherian by quasi-compactness and local finite type. Push forward the
normalization quotient to that cover and use `frame_centres` on its finite
closed support. This determines the finite set independently of the
assignment. Choose discs and models witnessing the assigned values on the
enlargement. The theorem `presentation` supplies the maps into the fibre
and their translated Cartesian squares. Each translated lift still has
the same projection, so the completion condition holds at every frame.
Taking constant coefficients calculates the centre of each lift, which
identifies the centres with those of `frame_centres`. Thus `framed_disc_sum`
computes the equivariant defect as the sum of the chosen dimensions.
