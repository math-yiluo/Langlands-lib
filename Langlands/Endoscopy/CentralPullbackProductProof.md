# The sign of the central multiplier under circle inversion

The theorem `Langlands.Endoscopy.RationalPullback.Central.Product.product`
proves [`ProductStatement`](CentralPullbackProduct.md). For each rational
index $d$, the twisted and ordinary operators can both be taken to be

$$
(T_d(z,h)v)(q)=(R(z,h)v)(q)=z\,v(qh)\qquad(\nu\text{-almost everywhere}).
$$

## Computing the two factors

Write $\Gamma=\{1\}\times\Lambda$ and $q=\Lambda k$. The section gives
$\Gamma(1,k)$, so right translation by $(z,h)$ gives $\Gamma(z,kh)$.
The ordinary phase is $z$. In the twisted formula the inverse automorphism
inverts the circle coordinate, giving $\Gamma(z^{-1},kh)$. Both points
project to $\Lambda kh$. At the twisted point the weight $\omega$ and the
phase from $\chi$ give

$$
 m_{(z,h)}(q)=\big((z^{-1})^{-1}\big)^2\,z^{-1}=z^2z^{-1}=z.
$$

`twisted_coordinates` proves the multiplier and projection identities by
quotient induction. The exponent of $z$ is therefore $+1$. Evaluating
$\chi$ at $(-1,1)$ gives $-1$, proving nontriviality independently of the
measure.

## Realizing both actions

The measure of `model Λ ν hν` is $\nu$. Because right translations preserve
it, pullback by $q\mapsto qh$ is a linear isometry on $L^2(\Lambda\backslash H,\nu)$.
In `translateOp` the preimage of $v$ is right translation of $v$ by $h^{-1}$,
by the multiplication law of [`quotientRightRegular`](../TraceFormula/QuotientRightRegular.md).
This proves surjectivity. In `productOp` multiplication by the complex
unit $z$ preserves invertibility and the norm. The identities `Lp.coeFn_smul`
and `quotientRightRegular_coeFn` give the displayed evaluation for each
choice of parameters and vector. Taking this one operator family for $R$
and for every $T_d$, the ordinary and twisted coordinate calculations give
the two clauses of `Realizes`.

The example tests the weight convention of C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, printed
pp. 1203–1204, especially the weighted action on p. 1204
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The [section model](CentralPullback.md) retains the compatibility
$\chi(\theta a)=\chi(a)\omega(a)$. The circle example does not impose the
additional normalization on the fixed subgroup in X.5.1. Indeed $(-1,1)$
is fixed by inversion.
