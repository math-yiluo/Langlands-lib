# Compact open level and Iwasawa decomposition for the local unitary group

The closed embedding of unitary points in local similitude points pulls the
compact open similitude level back to `unitaryLevel c`.

The proof of `unitary_exists_mul_mem_borel` uses the action of \(E\) on \(A\)
through \(K\). The involution is linear for this action since it fixes the
image of \(E\) in \(K\). The resulting presentation induces the same
rational involution and the same chart level and Borel on unitary points.

Assume that $p$ is unramified in $K$. The similitude Iwasawa decomposition
of a unitary point $g$ gives a level point $k$ with $gk$ upper triangular.
The diagonal part $t$ of $gk$ has the same multiplier as $k$.
The multiplier and its inverse are integral by
`KottwitzUnramified.multiplier_mem_integers`, so its valuation is one.
Unramifiedness gives the torus factorization $t=\lambda(p)u$ by
`KottwitzUnramified.Satake.torusValAux_spec`, with $u$ a diagonal level point.
It follows that the multiplier exponent of $\lambda$ is zero and $u$
has the multiplier of $k$. The product $ku^{-1}$ lifts to the unitary level,
and $gku^{-1}$ is upper triangular.
