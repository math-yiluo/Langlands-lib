# Residual arguments as lifts of the semisimple norms

Consider the explicit factors of Mœglin–Waldspurger I.2.2, pp. 32–33,
in the absolute formula I.6.3(13). After division by the Lie product,
`DiagramTransferRoots.lift` takes the [residual argument](RootResidue.md)
as a unit of the **field** of each root. Its valuation can be nonzero.
With trivial characters off zero at asymmetric roots, `leading_lift`
expresses the leading term times the type 3 correction as the product
of the characters on these lifts over the symmetric indices of
nontrivial dual norm. Omitted roots contribute one.

For any such index write $z$ for the value of the norm at the semisimple
point, $\tau$ for sign reversal, $a$ for the ambient denominator and
$b$ for the scaled Lie denominator. In the presence of a coroot system
and dual cycle, `dual_neg` gives dual norm $-1$ by restriction to the
signed orbit torus. Consequently only the following cases occur.

| Case | Lift $x$ | Exceptional value |
| --- | --- | --- |
| Ordinary | $(z-1)/a$ | $b/a$ at $z=1$ |
| Doubled | $z+1$ | $-b$ at $z=-1$ |

Assume $\tau(a)=-a$ and $\tau(b)=-b$. Then `lift_quotient` gives
$x/\tau(x)=z$ by substituting $\tau(z)=z^{-1}$ in the table. In
particular the value $2$ in the doubled case at $z=1$ lies in the
kernel of this quotient map. Its character value is still present in
the product.
