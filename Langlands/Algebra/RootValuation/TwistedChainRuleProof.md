# The determinant chain rule for twisted coordinates

`Langlands.RootValuation.twistedChainRule` proves both identities in
`TwistedChainRuleStatement` from `TwistedJacobian`. The input is the polynomial
identity `E.IsTwist B f g`. The proof uses neither an invariance assumption on
$f$ nor a nonvanishing assumption on its Jacobian.

Write $\rho$ for expansion by $t=u^\ell$, $M$ for `E.matrix B`, and $s_a$ for
the shift of the basis vector $E_a$. The entries of `linearForms M` are
$L_j=\sum_a M_{ja} Z_a$, so $\partial_a L_j$ is the constant polynomial with
value $M_{ja}$.

## Evaluating and differentiating the substitution

For $y_a=\rho(x_a)$, the coefficient of degree $r$ in $u^{s_a}y_a$ is zero
unless $s_a=r\bmod\ell$, since $0\leq s_a<\ell$. In the matching case it is
the coefficient of degree $\lfloor r/\ell\rfloor$ in $x_a$. Multiplying by the
coordinates of $E_a$ in $B$ and summing gives
$L(y)=\texttt{seriesCoordinates}\ B\ (E.\texttt{expand}\ x)$.
`eval_linearForms` uses this coefficient calculation as in `TwistedPolynomialProof`.

`pderiv_substitution` proves the formal chain rule for polynomial substitution
along a homomorphism of coefficient semirings. The proof proceeds by induction
on constants, addition and multiplication by a variable. In the last case the
product rule gives the inductive term and a sum in which only the derivative
with respect to that variable contributes.

Expansion commutes with evaluation and with partial differentiation in the
polynomial variables. Thus `expanded_jacobian` can replace the coefficientwise
expansion of $g_i$ by $f_i(L)$ before differentiating. Evaluating the chain rule
at $y$ gives
\[
  \rho((\partial_a g_i)(x)) = \sum_j (\partial_j f_i)(L(y))\,M_{ja}.
\]
The gradients form rows. Taking determinants of this matrix product and moving
ring homomorphisms through determinants gives
$\rho(\det(dg)_x)=J\det M$, where $J=\det(df)_{L(y)}$.

## The order of the determinant

In `order_matrix_det`, column $a$ of $M$ is column $a$ of the constant
change-of-basis matrix `B.toMatrix E.basis` multiplied by $u^{s_a}$.
Extracting these factors from the determinant gives $u^{\sum_a s_a}$ times
a unit, since `Basis.isUnit_det` gives a unit over $k$ and the constant
series map preserves units. Hence $\operatorname{ord}_u\det M=\sum_a s_a$.
Applying `PowerSeries.order_expand` and `PowerSeries.order_mul` now gives
\[
  \ell\,\operatorname{ord}_t\det(dg)_x
    = \operatorname{ord}_u J + \sum_a s_a.
\]
Both order identities hold in the extended natural numbers, including when
$J=0$ and both sides are infinite.
