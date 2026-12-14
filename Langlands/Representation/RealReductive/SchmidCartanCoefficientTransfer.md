# Transfer of the compact coefficients to the negative split rates

For a compact rank-one wall point $b$ in a theta-stable Cartan, let
$A$ and $B$ be the chamber denominators along the coroot $H$ and the compact
direction $T=E-F$, respectively. Primes denote their normal derivatives at
the origin. Let $a_w$ denote the wall weight, $r_w$ the real rate, and $s$
the reflection in the root of the wall. Weyl indices use the inverse action.

`exists_matchedWallCoefficients` gives a family $c_w$ such that locally for
$t>0$ the compact numerator is
$$
 B(z,t)\theta(b\exp(z+tT))=\sum_w c_w\exp(a_w(z)+i r_w t).
$$
For every $z$ in a neighborhood of zero and **all** $t>0$, the split
numerator is then
$$
 A(z,t)\theta(b\exp(z+tH))=
 \frac{i A'}{B'}\sum_{r_w<0}(c_w-c_{ws})\exp(a_w(z)+r_w t).
$$
The theorem assumes `IsConnectedRealPoints`, equality with the zero group,
a parameter real and nonzero on normalized coroots, the corresponding
regular central germ equations, a smooth regular class representative for a
Casimir eigendistribution, and the discriminant-weighted polynomial bound.
It does not specify the individual compact coefficients.

The proof uses regularity of the parameter for orbit injectivity and reality
of the exponents. [SchmidCartanCayleyExpansion](SchmidCartanCayleyExpansion.md)
produces the compact coefficients. Cartan semisimplicity gives the tangent
splitting by `isCompl_conjugationDifference_cartan`. Apply
[SchmidCartanCompactRay](SchmidCartanCompactRay.md) with the full Weyl set
and the negative rates as the selected indices. Finally,
`schmidSplitCartanNumerator_eq_negativeWallSum` reindexes the positive terms
by right reflection. This exchanges the two signs of the rate and accounts
for the subtraction in `negativeWallSum`.
