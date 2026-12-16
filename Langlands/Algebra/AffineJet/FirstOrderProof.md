# First-order expansion of polynomial maps over power series

`Langlands.AffineJet.firstOrder` proves `FirstOrderStatement` from
`Langlands.Algebra.AffineJet.PolynomialLifting`. Let $k$ be a commutative
ring, $J$ a finite type and $I$ any type. Write $X$ for the power series
parameter and $T_j$ for the polynomial variables. For a family
$f=(f_i)_{i\in I}$ of polynomials over $k[[X]]$ in those variables, take
$x,h\in k[[X]]^J$ with $X^M\mid h_j$ for every $j$, where $M\ge 0$.
Then for every $i$,

$$
X^{2M}\mid f_i(x+h)-f_i(x)-\sum_{j\in J}(\partial_j f_i)(x)h_j.
$$

For $I=J=\mathrm{Fin}\,n$ this gives the congruence of Goresky, Kottwitz
and MacPherson, *Codimensions of root valuation strata*, arXiv math/0601197v1,
§10.3, p. 21, display (10.3.2), with $X=\epsilon$. The congruence itself
requires no bound on the order of the Jacobian determinant.

## Proof

For a polynomial $p$, write $\Delta p=p(x+h)-p(x)$,
$S(p)=\sum_j(\partial_jp)(x)h_j$ and $R(p)=\Delta p-S(p)$.
`FirstOrder.eval_add_sub_dvd` proves $X^M\mid\Delta p$ and
$X^{2M}\mid R(p)$ together by `MvPolynomial.induction_on`.
Both expressions vanish on constants and preserve addition.

For $pT_w$, `dvd_mul_sub_mul` gives the first divisibility from the
congruences for $p$ and $T_w$. The product rule `pderiv_mul` gives
$S(pT_w)=x_w S(p)+p(x)h_w$, since only the summand with $j=w$ contributes
when differentiating $T_w$. Expanding the two evaluations now gives

$$
R(pT_w)=x_wR(p)+h_w\Delta p.
$$

The first term is divisible by $X^{2M}$ by induction. In the second term,
both factors are divisible by $X^M$, which explains the simultaneous induction.

`FirstOrder.eval_sub_dvd` takes $h=x'-x$ in the first divisibility to show
that evaluation preserves coordinatewise congruence modulo $X^M$.
`firstOrder` applies the second divisibility to $p=f_i$. By the definitions
of `evalArc`, `jacobianAt` and `Matrix.mulVec`, the sum $S(f_i)$ is the
$i$-th coordinate of the Jacobian applied to $h$.
