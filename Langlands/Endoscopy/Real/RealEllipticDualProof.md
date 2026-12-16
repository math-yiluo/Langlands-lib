# Sign and weight coordinates for dual Weil classes

`Langlands.Endoscopy.Real.realEllipticDual` proves
[`RealEllipticDualStatement`](RealEllipticDualStatement.md). For every $m$,
`EllipticWeil.normalClass` gives a bijection
$$
  \{\pm1\}^{m+1}\times\mathbb Z^m \longrightarrow \mathrm{H}^1
$$
onto the dual Weil classes of the twisted compact elliptic torus. The final
coordinate, indexed by `none`, contributes a sign only. In particular, when
$m=0$ the two classes are distinguished by this sign.

The quotient uses Kaletha's convention for the dual complex with trivial
rigidifying subgroup (§5.1, p. 38, `kaletha-disconnected-2210-02519-v2`).
For $D=1-\theta$ a boundary has the form $(w\mapsto w(g)/g,D(g))$.
This calculation describes the dual group of classes used in the
opposite-component formula of Kaletha–Mezo, Proposition 5.1.1, p. 31
(`kaletha-mezo-2605-06922-v1-pdf`), in the setting of AGIKMS, Appendix E.1,
pp. 195–197 (`agikms-2410-13504-v3-pdf`). The arithmetic pairing and the
endoscopic character identity are separate from this classification.

## Recovering the parameters

Suppose two normal cycles represent the same class. Both cocycles take the
value $1$ at $j$ by `angular_j`, so `normalized_unique` gives equality of
the cycles. Indeed, a boundary relating them must have $g^{-1}/g=1$ at $j$.
Such a $g$ is fixed by the Weil action and its last entry squares to one,
so the entire boundary is trivial. Equality of the point coordinates now
recovers the signs by `ellipticSigns_injective`.

At each index `some i`, `angular_complex` gives equality of the powers
$(z/\bar z)^a=(z/\bar z)^b$ for all $z\in\mathbb C^\times$. In `weight_unique`,
if $d=a-b\ne0$, take $u=\exp(i\pi/d)$. The one-coordinate case
`ellipticNorm_surjective 0` gives $z$ with $z/\bar z=u$. Since `Circle.toUnits`
preserves integer powers and is injective, $u^a=u^b$ on the circle.
Then $u^d=1$, contradicting $u^d=\exp(i\pi)\ne1$. This recovers every weight
and proves injectivity.

## Constructing a normal cycle in every class

By quotient induction take a representative and apply `normalize` to obtain
an equivalent cycle $(c,r)$ with $c(j)=1$. This normalization multiplies the
original cycle by the boundary of a coordinatewise square root of its value
at $j$. Now `normalized_signs` supplies $s$ with $r=\operatorname{ellipticSigns}(s)$.

For each fixed index `some i`, choose $n_i$ by `restriction_weight` so that
$c(z)_i=(z/\bar z)^{n_i}$ on the complex subgroup. On the last coordinate
`last_complex` gives $c(z)_*=1$. Thus `angular n` agrees with $c$ on the
complex subgroup. Both cocycles also take $j$ to $1$, so their cocycle laws
give equality at every $zj$. These cases exhaust the real Weil group by
`CompactBinary.cases_weil`. The normal cycle of $(s,n)$ therefore equals
$(c,r)$ and represents the original class.
