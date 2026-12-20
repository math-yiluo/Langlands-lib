# Descent of differences of chamber heights

The product of the root and height families in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–195, changes chamber differences by logarithmic terms of either
sign. `SignedProjectionStatement` gives an extension of the Euclidean
centralizer descent identity of `CentralizerDescent` to this setting. It
uses the polynomial dependence on heights underlying Arthur, *The local
behaviour of weighted orbital integrals*, §5, (5.5)–(5.7), pp. 248–249.
This module states two implications without proof.

`SignedHeight R a H` means $H=U-V$ with $-U$ and $-V$ positive orthogonal
on the chambers of $a$ for the root set $R$. `WeightLineStatement` asks
for the family property of the exponentials of $H+tK$ and a single
complex polynomial in the real variable $t$ giving their `twistedWeight`
whenever $H,K$ are signed heights. The degree bound is the dimension of
$a\cap\operatorname{centralSpace}(R)^\perp$. The wall condition is linear
in the heights before exponentiation. The formula on a regular line in
`ChamberWeight` then gives this bound by taking a power of a linear
polynomial for each chamber.

`SignedUnder R' R b a H' H` requires simultaneous decompositions
$H'=U'-V'$ and $H=U-V$. The pairs $(U',U)$ and $(V',V)$ each satisfy
`HeightsUnder`, which identifies the first height with the orthogonal
projection of the second on chambers refining the specified direction.
Assume the Levi space inclusions $b\subseteq a$ and
$\operatorname{centralSpace}(R')\subseteq\operatorname{centralSpace}(R)$.
For every transverse offset, `SignedDescentStatement` expresses the
weight of $H'$ as `descentWeight` of $H$ with the same section and
Euclidean measure factors as in `twistedWeight_eq_sum_descent`.

Indeed, replace the differences by $U'+tV'$ and $U+tV$. For $t\ge 0$
the positive identity applies. Each nonzero term of the descent sum
uses heights restricted to a face and hence also has polynomial
dependence on $t$. Equality on the half line determines the value at
$t=-1$. The conclusion uses the spectral weight even if the signed
heights fail the positivity condition for the convex hull formula.
