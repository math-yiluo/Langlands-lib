# The component of an ordered word in even orthogonal coordinates

AGIKMS define the determinant on the component group on p. 20 and describe the representatives on pp. 23–24. Remark 1.10.1 on p. 29 gives the key observation for an odd-dimensional self-dual block. The signed generators on pp. 29–30 include the residual label as well as the Weyl part. This is a derived comparison of their signs for the ordinary equation of Theorem 1.8.1(1), p. 27, and the connected restriction in Remark D.2.2, p. 182.

Let `P` be a `TablePlace` with positive residual degree and even orthogonal residual group. Its presentation has self-dual GL blocks. Assume a `TensorCatalog` over the same packet table. For each slot $j$ put $n_j=\dim(\psi_j)$ and let $f_j$ be its flip in $\mathbf F_2$. `SignedWordSignStatement` asserts that every slot outside the good type has even width and that

$$
\det(\operatorname{component}(z))=\det(s_0)+\sum_j f_j n_j\qquad\text{in }\mathbf F_2.
$$

The sum `bareParity` includes each occurrence. Permuting equal blocks has no effect on it.

`FullWordFrame` supplies a full orthogonal chart over a $p$-adic field. It identifies the ambient and residual identity components with the special orthogonal subgroups. It maps the parabolic into the standard flag parabolic and reads the residual projection in a full block Levi product. The flag satisfies the ordinary block condition of `EvenParabolicSignStatement`. Over a splitting field the bare representative or its inverse, multiplied on the left by a connected element, reads as a signed Tits matrix. Its block map has the indicated widths and signs and zero residual flip. No compatibility of the permutation beyond the block correspondence is needed for this sign test.

In these coordinates the bare representative is connected exactly when `bareParity` is zero. For any `SignedSource` on the same table the corrected representative is connected exactly when the **whole** component belongs to `plus`. Thus an odd bare parity and an outside residual label together give a connected corrected representative. Existence of the chart, the ordinary Whittaker equation and the extension comparison are separate matters.
