# Descent by rotation of the ramified parameter

`Langlands.RootValuation.twistedPolynomial` proves `TwistedPolynomialStatement`
from `Langlands.Algebra.RootValuation.TwistedPolynomial`. The proof uses the
polynomial identity in `InvariantInBasis` throughout, so it applies over finite
fields as well.

## Rotation of the substitution

Let $W$ be the matrix of $w$ in the basis $B$, and put $M=E.\mathrm{matrix}\ B$.
The linear forms `twistForm` are the entries of $MZ$ in $k[[u]][Z]$. Write
$\rho$ for `PowerSeries.rescale` by $\zeta$, acting on polynomial coefficients
and fixing $Z$. It sends $u$ to $\zeta u$ and fixes constants.

Column $a$ of $M$ is the coordinate vector of $E_a$ multiplied by $u^{s_a}$.
Expanding $E_a$ in $B$ and using $\zeta^{s_a}w(E_a)=E_a$ gives
$W\rho(M)=M$ in `rotate_column`. Summing against the variables gives
$W\rho(MZ)=MZ$ in `rotate_form`. Now `rotate_twist` evaluates the identity
$f_i(WY)=f_i(Y)$ at $Y=\rho(MZ)$. Since the coefficients of $f_i$ lie in $k$,
this gives
\[
  f_i(MZ)=f_i(W\rho(MZ))=f_i(\rho(MZ))=\rho(f_i(MZ)).
\]

## Existence and uniqueness

Every coefficient $p=\sum_r c_r u^r$ of this polynomial satisfies
$\zeta^r c_r=c_r$ for every $r$. If $c_r\ne 0$, cancellation and primitivity
of $\zeta$ imply $\ell\mid r$. Hence `descend_series` recovers $p$ by expanding
$\sum_m c_{\ell m}t^m$ under $t=u^\ell$. In `descend_polynomial`,
`MvPolynomial.mem_range_map_iff_coeffs_subset` applies this result to the finite
set of polynomial coefficients. Choosing the resulting polynomial for each
$i$ gives the desired tuple $g$. The coefficient of $u^{\ell m}$ recovers
the original coefficient of $t^m$, so expansion and its induced polynomial
map are injective. This proves uniqueness componentwise.

## Evaluation on arcs

For any $g$ satisfying `E.IsTwist B f g`, `MvPolynomial.map_eval` moves
expansion through evaluation at $x$. The twist identity and
`MvPolynomial.eval_eval₂` then reduce the computation to evaluating $MZ$ at
$Z_a=x_a(u^\ell)$. In degree $r$, `coeff_shift_expand` gives
\[
 [u^r]u^{s_a}x_a(u^\ell)=
 \begin{cases}
 [t^{\lfloor r/\ell\rfloor}]x_a(t) & s_a=r\bmod\ell,\\
 0 & \text{otherwise}.
 \end{cases}
\]
Here $0\le s_a<\ell$ ensures that a contributing term has exactly the stated
remainder. Multiplying by the coordinates of $E_a$ and summing recovers
`seriesCoordinates B (E.expand x)` in `eval_twistForm`. Substitution into $f_i$
proves the evaluation identity for each $i$.
