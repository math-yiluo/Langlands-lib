# The p-adic plane via the minimal parabolic

`PadicPlane.ordinary_application` derives the two character relations on
the ordinary $\mathrm{SO}_3$ Arthur plane from one calculation on its
exchanged packet. This specializes the
[p-adic realization criterion](LocalPadicPlane.md) for the ordered
transfer in [Atobe, Gan, Ichino, Kaletha, Mínguez and Shin](https://arxiv.org/abs/2410.13504v3),
§1.6 (pp. 21–23) and §5.4 (pp. 102–103).

## Main row

`InducedPacket` uses the chart of a connected group and a splitting of
its maximal split torus with one coordinate. It specifies a bijection
between the exchanged and current packet occurrences. For each matched
pair $\pi,\sigma$, it requires that $\sigma$ differ from $\pi$ and occur
as a subquotient of $i_{\varnothing}r_{\varnothing}\pi$ on the rational
points. Here both functors have the normalized convention.

`InducedPacket.realization` applies the
[rank-one calculation](LocalPlaneRank.md) to recover the sharp label
and the minimal support. Equality of labels yields a smooth isomorphism
with the sharp model. The rank computation gives the dimension of the
rationalized character space of the supporting Levi. A basis indexed by
`Fin 1` follows from finite dimensionality.

## Both ordered splittings

Under the [ordinary choice](LocalPlaneSides.md) the full side uses the
same key and hence the same main realization. The empty side has index
$\mathrm{SO}_1$. `Endpoint` specifies a splitting of its maximal split
torus with zero coordinates. The exchanged parameter agrees with the
original one, so the occurrences identify by the identity map.
`zeroRealization` uses the zero-root calculation and obtains a character
basis indexed by `Fin 0`. At the zero representative the main realization
is on the positive side. At any other representative it is on the
negative side.

With these realizations, the degree induction, ordinary block and swap
data, split even endpoint, twisted augmentation and matching comparisons
of `PadicPlane.application` give both character relations on the given
packet. The conclusion retains the point and row conventions, the plane
trace identity, multiplicity freedom, the prescribed pairing and the
negative sign in the twisted Euler trace. The result is conditional on
the stated inputs, including the occurrence bijection and subquotients.
