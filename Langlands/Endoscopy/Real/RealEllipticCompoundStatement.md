# Compound pairing on the elliptic fibre product

The starting point is [Kaletha–Mezo, Lemma 6.10.6, pp. 79–80](https://arxiv.org/abs/2605.06922v1),
in the setting of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1](https://arxiv.org/abs/2410.13504v3).
The lemma includes the fibre product of tori in a product, where the paired
classes have separate twisted and connected terms. Here we work on real
points of the connected side after passing to characters. We use the cycle
convention of `EllipticCohomology`, with the cocycle recorded before inversion.

Let \(Y\) be a topological abelian group with a continuous homomorphism
\(\pi:Y\to(S^1)^m\). It models the real points of the torus of lifts
mapping to the ordinary coordinates of the abstract norm. `compatible π`
consists of a twisted cycle \(p=(z,t)\) together with \(y\in Y\) such that
\(t_i=\pi(y)_i\) for every ordinary index. `Lifted π` is the quotient by
\((\partial a,1)\). Its map `inclusion` to twisted cohomology times \(Y\)
is continuous and injective. The proof of injectivity lifts a trivial first
class to a boundary and uses the unchanged second coordinate. Assuming
`RealEllipticCohomologyStatement`, `coordinates_of_lift` gives unique sign
coordinates with angles \(\pi(y)\), since a boundary has trivial ordinary
angles.

Use a normalized pairing \(P\) as in `EllipticPairing`. For a dual Weil
class \(d\) and continuous character \(\tau:Y\to\mathbb C^\times\),
`restrict` gives the character
\[
 [p,y]\longmapsto P(d,[p])\tau(y).
\]
An integral weight \(n\) on the common torus gives the pair `anti π n`
consisting of the normal class of \((1,n)\) and the inverse of the pullback
of \(n\) to \(Y\). With the cohomology comparison, `common_trivial` proves
that this pair restricts to the trivial character. `Dual π` divides by the
image of this map.

`RealEllipticCompoundStatement` asks that restriction induce a group
isomorphism from `Dual π` to all continuous complex characters of `Lifted π`.
This formulation is derived from the sign and circle description of twisted
cohomology. A lift retains its own \(Y\)-coordinate and a sign on each plane.
The angular character is already read on \(Y\), so changing which side
carries it produces the anti-diagonal relation. The statement does not
require surjectivity of \(\pi\).

For an isomorphism \(e\) with this restriction property, `deltaIII` evaluates
it on the class of the inverse frequency for \((r,b)\) together with \(\tau\).
By `EllipticWeil.normal_inverse`, for \(b_{\mathrm{last}}=0\) this inverts
the parameter cocycle and retains the sign. `split` separates the connected
character, and `cancel` gives
\[
 \Delta_{III}^{-1}\tau(y)=P(a(r,b)^{-1},[p])^{-1},
\]
where \(a(r,b)\) is the normal class. In `cancel_lift`, if the cycle
represents a signed Weyl lift from chart \(s\) to chart \(t\) with rotation
\(u\), `pairing_lift` evaluates this reciprocal as
\(L(w^*t/s,r)\chi_b(w^*u)\). This uses the reciprocal in (6.10.3).
The direct pairing evaluated in `EllipticSum.Section.comparison` is the
quantity before this last inversion.

The character calculation takes the connected character as input.
Identifying the parameter pair with the projection from the actual
endoscopic L-embeddings, and identifying this character model with the
geometric transfer factor, are separate comparisons.
