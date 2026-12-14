# Two rank-one root traces

`rankTwoLineRootProduct` is the product of the linear root traces on two ordinary inducing lines, multiplied by the inverse rank-two character lift constant for determinant twist zero. Its arguments include a pair of characters with open kernels and a rank-one cocycle.

Under the Hilbert pairing and diagonal cocycle hypotheses of `rankTwo_line_root_trace`, a line with character $\chi$ trivial on $\mu_n$ gives $n\chi(a)$ at the scalar $a$. Indeed the Weyl factor is one in rank one, the finite-dimensional character is the trace on the line, and `kpSplit_finsum_star` reduces the sum to $n$ equal terms. Consequently `rankTwoLineRootProduct_eq` gives

$$[F^\times:(F^\times)^n]\,\chi_0(d_0)\chi_1(d_1)$$

when both characters are trivial on the roots of unity of order dividing $n$. The factor follows from `rankTwo_lift_index`.

`kpLeviStar_singletons` identifies the blockwise star for singleton blocks in any rank with the central section `kpTorusPowerSection` for the untwisted cover under the stated diagonal restrictions. Each rank-one star has coefficient one by the diagonal star formula, and the block embedding gives the diagonal power.

These calculations specialize the terms in the normalized Jacquet character formula to the diagonal Levi.
