# The determinant of evaluation on a cyclic branch

In the setting of `OrbitProjection.invariantBasis`, suppose an $R$-linear
map $a:N\to S$ sends the branch basis $d_j$ to $u^j$ with $u^e$ the
image of $t\in R$. Here $S$ is a commutative $R$-algebra with compatible
$K$-algebra structure. `OrbitProjection.tensorEvaluation` evaluates the
first factor of a tensor and takes coordinates of the second factor in a
fixed $K$-basis $c$ of $V$. This construction commutes with precomposition
on the coefficient module by `tensorEvaluation_comp`.

Evaluate the invariant basis after projection to the branch. Its row $i$
is $u^{w_i}$ times the coordinates of the eigenvector $v_i$ in $c$.
This is `evaluationRows_invariantBasis`, obtained by evaluating the pure
tensors in `project_invariantBasis`.

Suppose the operator $f$ on $V$ preserves a perfect bilinear pairing.
`det_invariantBasis_sq` proves that the squared determinant of the rows is
the image in $S$ of

$$v\, t^{\dim_K V - \dim_K V^f},\qquad v\in R^\times.$$

Indeed `CyclicEigenbasis.det_scaled_sq` pairs inverse characters to give
the exponent. The remaining factor is the square of a change of basis
determinant over $K$, hence maps to a unit in $R$.

This is the normalized lattice calculation for the conductor term in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§3.7.4–5 and 3.8,
pp. 47–49. The module treats the evaluation and pairing as hypotheses.
