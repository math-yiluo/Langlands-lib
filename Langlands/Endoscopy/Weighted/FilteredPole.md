# The pole order on one filtered radical

`RankOne.FilteredPoleStatement` isolates the algebraic calculation in
Arthur, *The local behaviour of weighted orbital integrals*, §3,
pp. 236–238, from (3.1) through the definition preceding (3.4). It uses
the local parameter $t=ψ(b)-1$ for a reduced character, as in
[RankOneLimit](RankOneLimit.md). That module relates this parameter to the
symmetric difference used for the modified weights of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5, pp. 194–195.
The algebraic formulation works over any infinite field and does not use
absolute values.

Let $p$ be a polynomial map from two copies of $F^n$ to $F^n$ and $A(t)$
a square polynomial matrix of size $n$. Put

$$
 L_t=1-A(t),\qquad Δ_t(x)=p(-A(t)x,x).
$$

Suppose $L_t$ is invertible for at least one $t$. At every such parameter
assume the filtration hypotheses of [FilteredInverse](FilteredInverse.md)
with a common length $d$. Thus $L_t$ preserves the descending filtration
from $F^n$ to zero and the increment of $Δ_t$ by a vector of level $i$
agrees with its $L_t$-image modulo level $i+1$.

For a finite polynomial vector $f$ with $f(0)\ne0$, the statement gives a
unique natural number $k$ satisfying `Pole Δ f k`. This means there are a
scalar polynomial $u$ with $u(0)\ne0$ and a vector $P$ of polynomials in
$t$ with polynomial coefficients in the changed coordinate $z$ such that

$$
 P(t,Δ_t(x))=t^k u(t) f(x)
$$

for all $t,x$, with $P(0,z)$ a nonzero polynomial vector. The latter
condition is `Order P k k`. Here nonvanishing concerns the polynomial,
so individual specializations may vanish. On the generic set this is the
pole order at zero of $f(Δ_t^{-1}(z))$ in the parameter, with $z$ free.

Indeed the filtered inverse formula gives a polynomial expression in
$t,z$ and $\det(L_t)^{-1}$. Clearing the denominator gives an identity
on the invertible locus and hence everywhere by polynomial identity.
Remove the common power of $t$ from the numerator. This power cannot
exceed the order of the denominator, as evaluation at $x=0$ uses the
fixed coordinate $Δ_t(0)=p(0,0)$ and the nonzero vector $f(0)$. The
difference of the two orders is $k$. Comparing two formulas on the
invertible locus, surjectivity allows $z$ to vary freely. The resulting
cross product identity holds for all $t$ and the first nonzero
coefficients force equal orders. This argument supplies the algebraic
origin of the statement. Identifying the order with the root coefficient
in a particular group requires further representation data.
