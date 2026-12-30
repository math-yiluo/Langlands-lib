# Proof of the uniform bound and integrability

`chamberIntegrability` proves `ChamberIntegrabilityStatement` using the
simple-root condition in Waldspurger, *Le lemme fondamental implique le
transfert* (1997), §10.8, p. 222, (2). The proof uses finite volume to
pass from a uniform bound to the integral.

Let $D=\sum_{i,\alpha}m_{i\alpha}$. For a contributing nonzero row
choose $j$ maximizing $x_j$ among its nonzero coordinates. For a given
$\alpha$, the coverage hypothesis provides a nonzero coordinate $\ell$
with $m_{\ell\alpha}\ge 1$ and $x_\ell=r_\ell(h)$. Since each
$h_\beta+B$ is nonnegative,
$$
h_\alpha\le \sum_\beta m_{\ell\beta}(h_\beta+B)
\le x_\ell+DB\le x_j+DB.
$$
Together with the lower chamber bound this gives
$|h_\alpha|\le\max(0,x_j)+DB+B$. Both signs of every root logarithm
are bounded above by $D$ times this quantity. In particular
$$
e^{-x_i}\le e^{D(DB+B)}(1+e^{x_j})^D.
$$
This proves `controlledWeights`, which holds vacuously on the zero row.

Apply `chamberMajorant` with these constants to the test in row
coordinates. The equality `lieRow_adjoint` identifies each term at the
chosen representative with the corresponding evaluation on a scaled
row. Reindex the summable majorant by the rational coordinate bijection.
`lieThetaDescent` allows this choice of representative for each class
and proves continuity of both sums. The sum of the majorant therefore
bounds `lieThetaAbs` everywhere and also bounds the norm of `lieTheta`
by the triangle inequality. Finally `connectedReductiveFiniteVolume`
gives finiteness of the quotient measure, proving integrability of both
continuous functions.
