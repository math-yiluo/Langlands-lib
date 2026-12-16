# The exponent in the two local comparisons

`Langlands.Ngo.discriminantNormalization` proves
[`DiscriminantNormalizationStatement`](../DiscriminantNormalization.md).
It derives the local change of normalization in Ngô Bảo Châu,
[*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Publ. Math. IHÉS 111 (2010), §1.10.3 (p. 21), Theorem 1.11.1 and §1.11.3
(p. 22). The common volume is the multiplier in Proposition 8.2.5 (p. 144).
The calculation assumes the association of the local equations in $k[[X]]$.
Its geometric justification and the interpretations of masses as volumes times
orbital integrals are separate inputs for applications.

Since $g$ is nonzero and associated to $h(r r)$, this product is nonzero, so
both $h$ and $r$ are nonzero. In particular `PowerSeries.coe_toNat_order`
recovers all three extended orders from their natural values. The proof checks
the equality of natural numbers after embedding them into $\mathbb N\cup\{\infty\}$.
Writing $g=h(r r)u$ with $u$ a unit, `PowerSeries.order_mul` and
`PowerSeries.order_zero_of_isUnit` give
$$
d_G=d_H+(e+e)+0=d_H+2e.
$$

The finite field has positive cardinality $q$, so $s=\sqrt q$ is positive.
Thus $\Delta_G=(s^{d_G})^{-1}$ is nonzero. Dividing the inverse powers in
`discriminantFactor` gives
$$
\frac{\Delta_H}{\Delta_G}
=\frac{s^{d_G}}{s^{d_H}}
=\frac{s^{d_H}(s^2)^e}{s^{d_H}}=q^e.
$$

For any nonzero real $V$, its image in $\mathbb C$ is nonzero. Commuting $V$
past $q^e$ and cancelling it gives
$$
V O^\kappa=q^e(V SO)\quad\Longleftrightarrow\quad O^\kappa=q^e SO.
$$
This proves the common-volume equivalence for every $V>0$. For the discriminant
equivalence, rewrite $\Delta_H=q^e\Delta_G$, cast the product and power to
$\mathbb C$, and apply the same cancellation with $V=\Delta_G$. Neither
orbital value needs to be nonzero.
