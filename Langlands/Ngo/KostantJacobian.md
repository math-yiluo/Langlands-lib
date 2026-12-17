# The generic partial Jacobian of the translated family

This module connects the infinitesimal orbit calculation to formal polynomial derivatives for the slice of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.2, p. 9.

For a centralizer basis $c_j$, grade zero vectors $v_j$, and an invariant $P$, `mixed` denotes the polynomial
$$
Q(X,Y)=P\left(f+\sum_j X_j c_j+\sum_j Y_j v_j\right).
$$
`mixed_eval` and `toral_eval` follow from naturality under substitution. Consider the differential $D$ of $P$ at $f+\sum_j b_jv_j$ over a test algebra. Substituting $X=0$ and $Y=b$ with an additional $\varepsilon$ in coordinate $X_j$ gives the vector with first variation $c_j$. Comparison of dual number coefficients in `partial_left` gives $\partial_{X_j}Q(0,b)=D(c_j)$.

On the toral family, `contract` identifies $P(f+\sum_j Y_jv_j)$ with $P(\sum_j Y_jv_j)$ even over dual numbers. Perturbing the $j$th parameter therefore identifies the $j$th derivative of this last polynomial at $b$ with $D(v_j)$ in `partial_toral`.

`mixed_det` takes the polynomial algebra in the toral variables as test algebra and uses the universal tuple for $b$. For a square system of invariants it applies `det_centralizer` to these two identifications. Under the graded Borel decomposition and good characteristic, nonvanishing of the toral Jacobian implies that the matrix of first-block partials at $(0,Y)$ also has nonzero determinant.
