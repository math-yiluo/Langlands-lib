# Root tuples in the comparison of transfer factors

`ComparisonRootsStatement` isolates the calculation of $\Delta_{II}$ in the
proof of Kaletha, *Covers of reductive groups and functoriality*, Proposition
4.5.1, p. 66, using the tuples of §4.1, p. 55, before (4.1.3)
(`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).
The equivalence of representatives and the character follow Kaletha,
*On L-embeddings and double covers of tori over local fields*, Remark 3.1.3,
p. 1238, and Definition 3.2.1, pp. 1240–1241
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

Let $i:T\to G$ and $j:U\to H$ be maximal tori in connected reductive groups
over $F$, split over $K$. Take an $F$-isomorphism $f:U\to T$ and
$\gamma=f(\gamma_H)$ for $\gamma_H\in U(F)$. With $R$ the roots of $T_K$
in $G_K$, let $S$ consist of the roots in $R$ whose pullback by $f$ is
outside the roots of $U_K$ in $H_K$. This is `rootFinset` minus
`rootFinsetFrom` in `Langlands.Endoscopy.TransferFactor.MaximalTorus`.
In the endoscopic application $f$ is the admissible isomorphism for the
matching pair. The calculation only needs $\alpha(\gamma)\ne1$ for
$\alpha\in S$, algebraic `IsADatum` and `IsChiDatum` on $R$, and works over
any field extension with those data. In particular it uses no continuity or
local class field theory beyond the quadratic restriction in `IsChiDatum`.

`IsRootTuple` requires Galois equivariance on $S$ and
$x_\alpha/x_{-\alpha}=\alpha(\gamma)$. Generators of the extra sign on an
asymmetric orbit are omitted here, as for the tuples on p. 55.
`tupleChi` uses **Galois orbits** in $S$, evaluating $\chi_\alpha(x_\alpha)$
on one representative per orbit. For a symmetric orbit this is precisely
the single factor in Definition 3.2.1. In the asymmetric case the two
Galois orbits in a signed orbit together contribute
$\chi_\alpha(x_\alpha)\chi_{-\alpha}(x_{-\alpha})=
\chi_\alpha(\alpha(\gamma))$. This accounts for the different indexing
in `TransferFactor.deltaIIOf` and the display on p. 66.

The statement has four conclusions.

1. There is a tuple $y$ with $y_\alpha-y_{-\alpha}=a_\alpha$ on $S$.
   The two equations specify $y_\alpha=a_\alpha\alpha(\gamma)/(\alpha(\gamma)-1)$.
2. For two tuples $x,y$ above the same point the quotient of their character
   values is `tupleSign`, the product of the quadratic norm signs of
   $x_\alpha/y_\alpha$ over symmetric Galois orbits. In particular it is
   one for equivalent representatives in Remark 3.1.3.
3. For every tuple $x$ whose differences give the specified $a$-data on
   the **symmetric** part of $S$, `deltaIIOf` equals `tupleChi` evaluated at
   $x$. The extension over the other roots is arbitrary.
4. Conversely every tuple gives $a$-data on $S$ by differences, which
   can be used while retaining the original $a$-data off $S$. The resulting
   second factor again equals the character value.

This is a statement about representatives. It does not construct the
endoscopic cover or identify the other factors in Proposition 4.5.1.
There is no Weyl discriminant in this calculation.
