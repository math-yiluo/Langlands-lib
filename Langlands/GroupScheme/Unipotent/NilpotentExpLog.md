# Truncated exponential and logarithm of nilpotent elements

For a field $F$, an $F$-algebra $A$ and $N\in\mathbb N$ the module defines

$$
\mathrm{uexp}_N(a)=\sum_{i<N}\frac{a^i}{i!},\qquad
\mathrm{ulog}_N(g)=\sum_{0<i<N}\frac{(-1)^{i+1}}{i}(g-1)^i
$$

(`uexp F N a` and `ulog F N g`; in `ulog` the term $i=0$ has coefficient $1/0=0$ in Lean).
These are the exponential and logarithm series cut off before degree $N$. They commute with
$F$-algebra maps (`map_uexp`, `map_ulog`) and with evaluation of polynomials
(`eval_uexp`, `eval_ulog`).

## Results

Let $F$ have characteristic zero.

* `uexp_add_of_commute`: if $a,b$ commute and $a^N=b^N=(a+b)^N=0$, then
  $\mathrm{uexp}_N(a+b)=\mathrm{uexp}_N(a)\,\mathrm{uexp}_N(b)$. On nilpotent elements
  `uexp` agrees with Mathlib's `IsNilpotent.exp` for the $\mathbb Q$-module structure induced
  from $F$, so this is `IsNilpotent.exp_add_of_commute`. Consequences are
  `uexp_mul_uexp_neg` and `uexp_neg_mul_uexp`: $\mathrm{uexp}_N(\pm a)$ are mutually inverse
  when $a^N=0$.
* `ulog_uexp`: $\mathrm{ulog}_N(\mathrm{uexp}_N(a))=a$ when $a^N=0$.
* `uexp_ulog`: $\mathrm{uexp}_N(\mathrm{ulog}_N(g))=g$ when $(g-1)^N=0$.
* `uexp_sub_one_pow`, `ulog_pow`: $(\mathrm{uexp}_N(a)-1)^N=0$ and
  $\mathrm{ulog}_N(g)^N=0$ under the same hypotheses.

## Proof of the inverse formulas

First let $B$ be a commutative $F$-algebra. For $b\in B$ with $b^N=0$ ($N=n+1$) consider the
polynomial $L=bX\in B[X]$, so $L^N=0$. Formal differentiation gives
$\frac{d}{dX}\mathrm{uexp}_N(L)=L'\,\mathrm{uexp}_N(L)$ (`derivative_uexp`) and, for
$M$ with $M^N=0$, $\frac{d}{dX}\mathrm{ulog}_N(1+M)\cdot(1+M)=M'$ (`derivative_ulog_mul`);
both use only that the truncated series are the full series modulo the vanishing powers. Since
$\mathrm{uexp}_N(L)$ is a unit, the derivative of $\mathrm{ulog}_N(\mathrm{uexp}_N(L))-bX$ is
zero. In characteristic zero a polynomial over $B$ with zero derivative is constant
(`eval_eq_of_derivative_eq_zero`: its coefficients of positive degree are killed by the
invertible integers), so comparing the values at $X=1$ and $X=0$ gives
`ulog_uexp_of_comm`. For `uexp_ulog_of_comm` one takes $c$ with $c^N=0$, the polynomial
$1+cX$ and its inverse $q$, and shows that
$\mathrm{uexp}_N(\mathrm{ulog}_N(1+cX))\cdot q$ has zero derivative.

For a general (noncommutative) $F$-algebra $A$ and $a$ with $a^N=0$, the $F$-algebra map
$F[X]/(X^N)\to A$, $X\mapsto a$, transports the identities proved in the commutative algebra
$F[X]/(X^N)$, because `uexp` and `ulog` commute with algebra maps. This gives `ulog_uexp`
and, applied to $g-1$, `uexp_ulog`.
