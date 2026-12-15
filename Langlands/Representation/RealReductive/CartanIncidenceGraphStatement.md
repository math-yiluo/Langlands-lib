# Polynomial incidence equations for a Cartan flag and a root gallery

`CartanIncidenceGraphStatement` combines the adjoint and flag incidence equations with a fixed branch of the gallery graph. The polynomial input consists of a group matrix, its complex adjoint, a lower unipotent flag coordinate $N$, an upper representative $T$, and the gallery arguments. The flag representative is $K=kN$ with fixed $k$. The polynomial output consists of equations $p$ and root parameters $q$.

Assume the bracket, center and triangular conditions in the statement, $KT=\operatorname{Ad}(g)K$, and $\det(1-T^{-1}P)\ne0$, where $P$ projects onto the negative root spaces. For a run with the prescribed branch, $q$ gives its parameters. Its arguments extend to a function of the upper representative, real $C^1$ at $T$. Nearby, this function solves the polynomial equations for any compatible group element and lower flag coordinate satisfying the indicated incidence conditions.

On the kernel of $dp$ the group matrix variation determines the whole variation. It is the left translate of a real Lie algebra vector $X$. Set $e=K(1-T^{-1}P)$ and $z=e^{-1}(1\otimes X)$. Then
$$
\delta N=-N\operatorname{ad}(Pz),\qquad
\delta T=T\operatorname{ad}(z-Pz),\qquad
\delta q=J(\delta T).
$$
Here $J$ is complex linear. Its matrix on the ordered positive directions $T\operatorname{ad}(b_j)$ has determinant equal to the nonzero product of the run's diagonal coefficients. The squared absolute determinant times the final absolute positive minor equals the initial absolute positive minor times $\prod_i\max(1,|q_i|)^2$.

These formulas come from differentiating the three graph systems together and inverting the flag differential.
