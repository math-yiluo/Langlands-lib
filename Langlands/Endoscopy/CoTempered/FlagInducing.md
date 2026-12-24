# A common inducing representation on the flag models

In the comparison of paths of AGIKMS, Theorem 6.5.1, Steps 1 and 2 one may keep a common Levi embedding and vary the parabolic. In these coordinates a vertical step uses the identity representative. The reflection changes the inducing representation by the inverse automorphism of the Levi. This module implements those choices on the actual subgroups of rational points.

`FlagSeries.lift_symm` computes inverse conjugation in rational Levi coordinates. Apply the formula for the forward lift to the inverse image of a point, then compose with the inverse algebraic isomorphism. `FlagTorus.inducing` pulls a smooth representation of the common rational Levi back to each literal Levi point subgroup. Admissibility and finite length transfer by the Levi homeomorphism.

The equality of composite Levi inclusions permits the identity representative for `vertical`. Its map on Levi points becomes the identity in rational coordinates. A representative normalizing the common embedding defines `reflection` at each flag. For `translatedVertical`, both translated actions on an inducing vector evaluate the same original representation at the inverse image under the same Levi automorphism. The comparison of the actions uses `lift_symm` twice and the formula for the identity representative. The characters in both columns agree under the identity Levi map.

All three coefficient identifications act by the identity at every twist. `representatives` verifies the product equality on each square at the level of elements of the ambient group. This conclusion concerns the lifts and the inducing vectors. The equality of integrals also involves their domains, measures and normalization factors.
