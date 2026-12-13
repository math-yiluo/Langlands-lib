# Comparison of cyclic induction germs at a reduced slope

`CyclicInductionGermsStatement` gives Waldspurger (1991), VIII.1, in
multiplication coordinates under the rank bound $N<p$. Let $K/F$ be a
finite extension of $p$-adic fields, $E/F$ an unramified Galois intermediate
extension of degree $r$, and $N=[K:F]=rm$ with $m=[K:E]$. Use integral bases
of $E/F$ and $K/E$, a cyclic generator $\sigma$, a continuous character
$\kappa$ with kernel the norm subgroup, and a unit eigenvector with
eigenvalue $(-1)^{m(r-1)}$ for $\sigma$.

Let $\gamma'$ represent multiplication by a generator of $K/F$ over $E$
and suppose its restriction $\gamma$ is regular semisimple. Write $m=es$
and $\operatorname{ord}_E\det\gamma'=ds$, with $e>0$ and $\gcd(e,d)=1$.
Use scaling units of order $-d$ over both fields. The standard maximal
compacts have volume one, the centralizer Haar measures have equal ambient
pushforwards under restriction, and the quotient measures are compatible.
For any corresponding compact germ expansions (twisted by $\kappa$ over
$F$ and ordinary over $E$), the coefficients satisfy
$\Delta(\gamma')g_F(\beta)=g_E(\beta)$ for every partition $\beta$ of $s$.

`cyclicInductionGerms` computes the total rank from the given bases and
applies `cyclicInductionGermReduction`. For every possible minimal factor
$\delta$, the tower formula gives $[K:F(\delta)]\leq [K:F]<p$. Thus
`cyclicInductionPrincipalGerms` applies even if $\delta$ is scalar.
The intermediate field $F(\delta)$ lives in the universe of $K$, so this
application permits independent universes for the original $F$ and $K$.
