# The determinant on the quotient by the two diagonal blocks

Use two isotropic axes per plane. Let $i^*$ denote the other axis of the same plane. Following the skew condition of `EllipticDiscriminant.skew`, `SignBlock.splitSkew` consists of the complex matrices with $X_{ij}=-X_{j^*i^*}$. The plane index can be any type. A function $u$ on the planes with values in the integral units partitions them into a positive and a negative block.

`rectangle` reads the entries with positive row and negative column. To extend prescribed entries, put them in this rectangle, set the remaining entries to zero, then subtract the transpose with both axes exchanged. This proves `rectangle_surjective`. Its kernel `blockDiagonal` consists exactly of the matrices vanishing on pairs of axes of different signs. For the opposite rectangle this follows from skew symmetry. The quotient equivalence `rectangleEquiv` is the first isomorphism theorem applied to this restriction.

A tuple $t$ of nonzero complex numbers gives the eigenvalues $t_i,t_i^{-1}$ on the two axes of plane $i$. The map `skewAction` multiplies each matrix entry by the ratio of the eigenvalues for its row and column. Exchanging axes inverts the eigenvalues, so the ratio is unchanged by taking the opposite transpose. In finite dimensions `skewAction_matrix` writes this action as diagonal conjugation.

By the entry formula the restriction intertwines `skewAction` with `mixedAction`. This proves stability of the kernel, and `rectangleEquiv_action` gives the intertwining identity for the induced action `quotientAction`. For finite plane index, `det_quotientAction` conjugates one minus that action by `rectangleEquiv` to obtain
\[
 \det(1-\mathrm{quotientAction}(u,t))=\mathrm{mixedDisc}(u,t).
\]
This calculation extends the rectangular matrix formula in `ProductRealRotationMixedDet` to a skew matrix quotient. It uses no regularity hypothesis and allows an empty block.
