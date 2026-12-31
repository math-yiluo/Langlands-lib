# Ordinary orbital descent on a smaller chart

`ordinaryExponential` proves [OrdinaryExponentialStatement](OrdinaryExponential.md). Intersect the
source of the original chart with an open neighborhood on which the exponential
formula holds and with the inverse image of its convergence ball. This choice
of chart $f$ uses no orbital representatives. Injectivity of $\rho$ and
$i(0)=0$ give $f(0)=1$.

Conjugation by $\rho(j)^{-1}$ is an $F$-algebra automorphism. It commutes with
the exponential. The theorem `exponentialConjugacy` gives injectivity on the
union of the automorphic images of the convergence ball, so the conjugate of
$i(x)$ need not itself lie in the ball. Together with injectivity of $\rho$
and the equivariant injection $i$, this proves the transporter equivalence
for $x,y$ in the source of $f$ and every $j\in H$,

$$
 j^{-1}f(x)j=f(y) \quad\Longleftrightarrow\quad j^{-1}\cdot x=y.
$$

A representative transported to $f(v)$ gives a separable exponential by
invariance of its minimal polynomial under the same automorphism. Apply
[exponentialAlgebra](ExponentialAlgebraProof.md) at exponent one. The minimal polynomial of $i(v)$ is
then a separable annihilator, so `skewOrbitClosed` makes the orbit of $v$
closed. The chart and these closed orbits give the rows and their individual
integral comparisons by [ordinaryRows](OrdinaryRowsProof.md). Each retained
index has the original factor and its group class recovers the original
quotient integral on every test. The equality with the full weighted sum
holds for tests supported in the target of $f$.

For a fixed test, `GermDilation.small` puts its dilations in the source of $f$
eventually. Every point in the support of the transported group test pulls
back under the original chart to the support of the dilation. Thus that same
group test satisfies `InChart` for $f$. Apply the local formula for the
projected distribution and the scaled identity from `ordinaryRows`. If
$\dim_F X=d+r$ and $q_n=\operatorname{dilationRadius}(t_n)$, these give

$$
 SO_\gamma(\pi(M_n\varphi))=((q_n^2)^r)^{-1}R(t_n,\gamma)(\varphi).
$$

The threshold depends on the test and works for every $\gamma$ since both
support conditions hold before choosing the index.
