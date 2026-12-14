# Determinant exponents as multiplicities

For a product of split matrix algebras, `cornerScale s i t` multiplies the $i$th coordinate at the factor $s$ by $t$ and leaves all others unchanged. This diagonal element tests the multiplicity needed in `splitGenerator`.

For an idempotent $P$, `det_scale_projection` computes the determinant of $1+(t-1)P$ by decomposing the space as image times kernel. The result is $t$ raised to the dimension of the image. A representation sends the diagonal matrix unit to such an idempotent. Hence if its determinant character is a product of powers of the individual determinants, evaluation on `cornerScale` gives an equality between two powers of $t$ for all $t$. Over an infinite field these monomials agree as polynomials, so their degrees agree. This proves `finrank_corner_of_det` in arbitrary characteristic.
