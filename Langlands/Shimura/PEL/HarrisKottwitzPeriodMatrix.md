# Reduction of the period matrix

Let $M$ be a Dieudonné module over a perfect field $k$, with a Witt basis on which $F^r$ agrees with a linear operator $\pi$ commuting with $F$. Suppose the fixed field of the $r$-fold Witt Frobenius in the Witt fraction field is the image of $J$, and that the integral elements in this image come from $O\subset J$. The latter condition gives `integralEmbedding` from $O$ to the Witt ring by taking unique preimages.

In the descended dual basis, `periodMatrix` has columns the coordinates of $p\Phi$ on the basis vectors, where $\Phi$ denotes the descended dual Frobenius. The inclusion `fixedF_mul_p_integral` makes these coordinates integral. The columns record basis images even though Frobenius is semilinear.

This is a coordinate consequence of dual period descent. By `fixedBasis_repr`, coordinates after extension to the Witt fraction field are evaluations on the original basis. Applying the formula to $p\Phi$ recovers precisely the integral evaluations `upperLift` from the Frobenius quotient construction. Hence `periodMatrix_reduction` gives `boundaryMatrix` after applying the constant coefficient map to the Witt entries. In particular `boundaryEquiv` describes the dual of the Frobenius quotient by the span of the reduced columns.
