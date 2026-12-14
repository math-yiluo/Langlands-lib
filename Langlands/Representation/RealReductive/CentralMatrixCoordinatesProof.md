# Detecting central directions by matrix entries

`centralMatrixCoordinates` proves `CentralMatrixCoordinatesStatement`.

Let $\rho$ be the complexification of left multiplication on the ambient algebra. For each real central Lie algebra vector $X$, its adjoint under the defining involution is still in the Lie algebra and thus commutes with $X$. By `isSemisimple_lmul_of_normal` the left multiplication is semisimple, and `isSemisimple_baseChange` preserves this over $\mathbb C$. These operators commute. Their simultaneous generalized eigenspaces span, and each generalized eigenspace equals its eigenspace. Choose a basis $b$ among the simultaneous eigenvectors.

Use the matrix entries $\varphi_{ij}$ of $\rho$ in this basis. Extend the diagonal entries restricted to the Lie algebra by complex linearity to obtain $\mu_j$. The real and imaginary parts of a complex central element are real central, by applying the two coefficient projections to its brackets with real vectors. Thus its extended action on $b_j$ is multiplication by $\mu_j$. If all these values vanish, the extended action is zero. Evaluating it on the algebra unit shows both real and imaginary parts vanish. Multiplicativity of $\rho$ and linear extension now give the translated differential formula for the entries.

Finally, the $j$-th diagonal entry of $\rho(g^{-1})\rho(g)$ is one. The triangle inequality bounds it by the number of terms times the norm of the largest product in its expansion. This proves the claimed lower bound, including the vacuous case with no columns.
