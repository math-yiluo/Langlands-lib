# First variation of a squarefree polynomial

Let $k$ be a perfect field of prime characteristic $p$ and let $f$ be a
squarefree polynomial in a finite family of coordinates $x_i$. Introduce
independent velocity coordinates $v_i$. In $k[x][v]$, the polynomial
`firstVariation` is
$$
  \sum_i \frac{\partial f}{\partial x_i} v_i.
$$
`FirstVariation.isRelPrime` shows that this polynomial and $f$ have only
unit common divisors. This is the algebraic input for imposing a simple
intersection with a reduced discriminant via a first jet.

A divisor of the nonzero constant polynomial $f$ in the velocity ring
lies in $k[x]$. If it also divides the first variation, it divides each
coefficient $\partial_i f$. Write $f=ga$ for such a divisor $g$. Since
$f$ is squarefree, $g$ and $a$ are relatively prime. Applying the product
rule and cancelling $a$ in the divisibility relation gives
$g\mid\partial_i g$ for each $i$.

The operator $x_i\partial_i$ multiplies the coefficient at exponent $m$
by $m_i$, so its output has support contained in that of its input.
Consequently a nonzero $\partial_i g$ has strictly smaller total degree
than $g$. All partials must vanish. The coefficient formula now implies
$p\mid m_i$ for every exponent in the support and every $i$. Divide
those exponents by $p$ and take $p$th roots of the coefficients in $k$.
Additivity of Frobenius gives $g=b^p$. As $g$ is squarefree and $p>1$,
$g$ is a unit. This proves `FirstVariation.unit_of_dvd_partials` and hence
the assertion in the velocity ring.
