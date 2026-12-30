# A norm lift supported on the chosen places

`Theta.DivisorLift` is an integral construction for the passage from the
[degree-two comparison](TateLatticeH2Statement.md) to the finite global band.
Its support correction implements the idea of Kaletha, *Global rigid inner
forms and multiplicities of discrete automorphic representations*, §3.3,
Lemma 3.3.2(3), pp. 26–27. The identity-row lift and the integral test-function
form of the norm are derived here for the [regular presentation](ThetaResolution.md).

Let $i$ be an admissible index with quotient $Q$, exponent $N$ and set of
places $S$. Write $W$ for the places above $S$, with chosen lifts $\dot v$.
Let $X$ have a presentation as above for $Q,N$ and the coefficient group $A$.
Given an equivariant additive map $d:X\to\mathbb Z^W$ of degree zero,
`exists_divisorLift` produces an additive $P:X\to\mathbb Z^S$ of degree zero.
Every entry of $P(\beta_{qj})$ is divisible by $N$, and for all integer
functions $f$ on $W$ one has
$$
 \sum_{q,v} f(q\dot v) P(q^{-1}x)_v=N\sum_w f(w)d(x)_w.
$$
Thus the norm of $P$, extended by zero away from the chosen lifts, is $N d$.
Testing against the indicator of $w$ gives `norm_at`. In `prod_norm` one
uses this exponent identity for each $w$ and reorders the finite products to
obtain, for any $z$ on $W$ valued in a commutative group,
$$
 \prod_{q,v} z(q\dot v)^{P(q^{-1}x)_v}
   =\left(\prod_w z(w)^{d(x)_w}\right)^N.
$$

## Construction

Start with $r(x)=\sum_j x(1,j)\beta_{1j}$. Translating this row by $q$
and precomposing by $q^{-1}$ gives the $q$-row, so that
$\sum_q q r(q^{-1}x)=N x$ by `Presentation.expansion`. Moreover
$r(g\beta_{qj})$ is either zero or $N\beta_{1j}$. Set $b(x)=d(r(x))$.
Equivariance and a change of place variable give the required norm formula
with $b$ on all of $W$ (`initial_norm`).

For each $w$ over $v$, choose $g$ with $g\dot v=w$. By `CoversElements`
there is $u$ with $g\dot u=\dot u$. Use the following contribution to $P(x)$
from $w$, allowing $u=v$,
$$
 b(gx)_w [v]+\bigl(b(x)_w-b(gx)_w\bigr)[u].
$$
Its degree is $b(x)_w$. Summing gives degree zero, and the divisibility on
the permutation basis follows from the formula for $r(g\beta_{qj})$.
In the norm sum, reindex $q$ by $qg$ in both terms involving $b(gq^{-1}x)_w$.
Their test functions become $f(qw)$ and $f(q\dot u)$ respectively. The two
contributions at $u$ cancel, leaving the original norm (`move_norm`).
