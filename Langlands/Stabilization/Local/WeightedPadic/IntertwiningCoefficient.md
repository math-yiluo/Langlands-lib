# Coefficients of continued standard intertwining operators

`IntertwiningCoefficientStatement` concerns two rational charts $L,Q$ with
common twisted Levi over a nonarchimedean local field of characteristic zero.
Fix a full lattice $\Lambda$ identifying the twisted height image, a tempered
inducing representation $\tau$, and finite dimensional models $i,j$ for the
full fixed spaces at a common open subgroup contained in the compact picture.
Use any radical measure $m$ for this ordered pair.

Suppose $A$ is an operator fraction satisfying `IntertwinerFraction.Continues`.
Write $P_x$ for the numerator operator at $x\in\Lambda$ and $d_y$ for the
denominator coefficient at $y$. For an input $v$, a compact picture point
$k$ of $Q$, and **any algebraic linear form** $\ell$ on the inducing space,
$$
\ell\big(j(P_xv)(k)\big)=
\sum_{y\in\operatorname{supp} d} d_y
\int_{q_k(a)=x-y} \ell\big(i(v)(u k)\big)\,d\nu(a).
$$
Here $a$ is the class of $u\in U_Q$ modulo $U_L\cap U_Q$ on the left,
$q_k(a)$ is the $L$-height of $uk$, and $\nu=m.\nu$.

This internal identity combines Fourier coefficient uniqueness from
`IntertwiningFourier` with compactness from `IntertwiningHeightFiberStatement`.
Smooth linear forms suffice for the convergent weak integrals. Compactness
of individual fibers makes the coefficient integrals finite dimensional,
which allows testing the identity against the whole algebraic dual. This
includes tests obtained by evaluating a section of an inner induced model.
