# Elliptic weights for the three global twists

`HeckeWeightStatement` specializes Arthur, *The endoscopic classification of
representations*, (3.2.4)–(3.2.6), pp. 135–137, and Mok, arXiv:1206.0882v5,
(4.2.4)–(4.2.7), pp. 89–90. Use an elliptic datum \(D\) with
[`GlobalData`](../Coefficient/Global.md), a reductive matrix model and a
diagonal Cartan for the endoscopic dual.

Write \(r\) for restriction from fixed points to fixed characters on
the moving lattice and \(q\) for `centralDefect D`. For arbitrary such
data `HeckeCentre.corrected` is
\[
 \frac{\iota(G,G')}{[\operatorname{target}(r):\operatorname{im}(r)]q}.
\]
The first conclusion identifies this number with the Mœglin–Waldspurger
coefficient \(i\), using the [global comparison](../Coefficient/Comparison.md).
It retains both indices even if the determinant and component order differ.

## Matrix hypotheses and conclusions

`HeckeCentre.Model L c` uses the lifts and coordinates of
[the component calculation](KappaOrders.md). Its three constructors
use the following actions, with \(a\) the pinned inverse transpose.

| Dual | Weil action | Twist | \(c\) |
|---|---|---|---|
| \(\mathrm{GL}_N\) | trivial | \(a\) | 2 |
| \(\mathrm{GL}_N^2\) | interchange through a quadratic quotient | \((x,y)\mapsto(a(y),a(x))\) | 2 |
| \(\mathrm{SO}_{2m+2}\) | middle swap through \(\eta\) | middle swap | 1 |

The general linear identifications are continuous and \(N>0\).
In dimension two the orthogonal model requires nontrivial discriminant
and commutativity of the binary special orthogonal group explicitly.
The actions come from Arthur §1.2 and Mok (2.1.1)–(2.1.2).

In these models the statement gives
\[
 |\pi_0(\kappa_G)|=j=c,\qquad r\text{ surjective},\qquad q=1,\qquad
 i=\iota=c^{-1}\iota_{\rm KS}.
\]
Here \(j\) is the absolute determinant on the moving quotient.
The reason to expect surjectivity is that \(\kappa_G\) is finite.
In [lattice coordinates](../Coefficient/ArthurDeterminant.md) this
leaves no free summand of the coinvariants, so the moving lattice is
the whole lattice.

For the central index use the [outer kernel](../../Endoscopy/Data/Out.md)
and the description of [central lifts](../Coefficient/Automorphisms.md).
In the quadratic general linear model the diagonal scalars are fixed,
and the inverse pairs of scalars form a connected group centralizing
the twisted element. Together they generate the full centre. In the
split model and in orthogonal dimension at least four all central
elements are fixed. In dimension two the twisted centralizer inside
the dual is finite, so the endoscopic dual is trivial and a central
lift must itself be fixed.

Finally assume [factorwise cyclic actions](HeckeKernels.md) on both
character modules. Then \(k=1\) and the common coefficient is
`HeckeCentre.weight D c`, the reciprocal of the product of \(c\),
the barred centre order and the order of the outer group.

The statement takes the cited coefficient comparisons, the outer kernel
and automorphism index formulas, the even fixed centre and component
calculations, and the cyclic and factorwise localization results as premises.
