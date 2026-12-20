# Restricting the convergent Weyl integral

`MainDiagram.RawIntegralStatement` is the comparison of the two
unnormalized integrals underlying Step 3 of AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, Theorem 6.5.1
(pp. 115–116). It uses §1.7 in the form `GenericIntertwining.Lift.Realizes`.

Use the parabolics $P=MN$ and $P_0=M_0N_0$ of `Reflection`. The ambient
group is locally compact, Hausdorff, second countable and nonarchimedean,
and both Levi subgroups are closed. Take the same representative $w$ for
`onOuter` and `onInner`. The translated representations use pullback by
conjugation by $w^{-1}$. Write $I$ and $I_0$ for normalized induction from
$P$ and $P_0$.

For smooth representations $\pi$ of $M$ and $\sigma$ of $M_0$, assume an
embedding $j$ of $\pi$ into the normalized induction of $\sigma$ inside
$M$. `Inclusions` specifies two maps

$$
 i:I(\pi)\to I_0(\sigma),\qquad i':I(w\pi)\to I_0(w\sigma).
$$

Both use the formula $f\mapsto(g\mapsto (j(f(g)))(1))$. This is the
identity evaluation of the two-variable realization in Step 3. The maps
are given with their equivariance and these evaluation formulas.

Assume the quotient homeomorphism with the representative formula and
measure preservation of `RadicalComparisonStatement`. The measure on the
maximal quotient is the pushforward of Haar measure on $N$. The operators
$J:I(\pi)\to I(w\pi)$ and $J_0:I_0(\sigma)\to I_0(w\sigma)$ are each
required to give the corresponding integral of $f(w^{-1}ng)$ at every
$g$, with descent to the left quotient, absolute convergence against all
smooth dual tests and the specified representing vector.

The conclusion is $J_0i=i'J$. In applying the integral conditions one must
account for smoothness of the tests. In particular the hypotheses do not
require composition with evaluation at $1$ to take smooth dual tests for
$M_0$ to smooth dual tests for $M$. This is a statement on the convergence
region. It leaves the meromorphic continuation and multiplication by the
normalizing factors to separate arguments.
