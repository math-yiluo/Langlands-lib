# Comparing the sections and interchanging the constant term sums

`CompactSystem.DescentGeometry.compactThetaDescent` proves
`CompactSystem.DescentGeometry.CompactThetaDescentStatement`. The source is
the Lemma of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.1.6, and its proof, printed pp. 948–950 (PDF
pp. 388–390), `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`. The
equality (9) of the two parabolics is proved here by uniqueness of affine
intersection points, in place of identifying the unique intermediate Levi
of (8). The interchange of sums in (6)–(7) becomes the matrix case of the
transport theorem `CompactSystem.compactThetaTransport`.

Write $d(G,H)$ for `S.d G H` and $b(G,L,K,H)$ for `S.innerD G L K H`, and
$\mathcal A^G_H$ for `b H ⊓ (b (j G))ᗮ`.

## Equality of the sections

`descent_nonneg` shows that `Weighted.descentD` is nonnegative: it is a
square root of a Gram determinant or zero. Hence every product
$d(L,K)\,b(G,L,K,H)$ is nonnegative (`product_nonneg`).

`point_mem` uses `GMFamily.existsUnique_descentPoint` when $d(L,K)\ne0$: the
point `innerPoint G L K` then lies in $\mathcal A^L_K$ and differs from
$\xi_G$ by a vector of $\mathcal A^L_M$.

`sections_eq` proves (9). Let $d(L,K)\,b(G,L,K,H)\ne0$. Then
$L\le G$, $K\le jL$, $K\le H$ and $H\le jG$. By `ProductLaw` the coefficient
$d(G,H)$ is a sum of nonnegative terms, one of them positive, so
$d(G,H)\ne0$. Two more applications of `existsUnique_descentPoint` give the
unique point for the outer section `Q G H` and a point for the inner section
`innerQ G L K H`. The inner point lies in $\mathcal A^G_H$, and it differs
from `innerPoint G L K` by a vector of $\mathcal A^G_L$. Its difference from
$\xi_G$ is therefore the sum of a vector of $\mathcal A^G_L$ and a vector of
$\mathcal A^L_M$. Both lie in $\mathcal A^G_M$, because the component of $L$
lies in `m` and the component of $G$ lies in that of $L$. So the inner point
satisfies the defining conditions of the outer point, and uniqueness
identifies the two points. Both sections are the root sets
`GMFamily.descentSection` taken positive at these points, so they are equal.

## The constant term of the recursion

`expand_term` multiplies the compact descent law `CompactDescent` for an
intermediate $L$ by $d(L,K)$:
$$
d(L,K)\,\mathrm{ct}_{LK}(C^G_L f)=\sum_H d(L,K)\,b(G,L,K,H)\,
D^H_K(\mathrm{test}_{GH}(Q_{GH})f).
$$
Here the inner section has been replaced by $Q_{GH}$ in each term with a
nonzero coefficient, by `sections_eq`. If $d(L,K)=0$ both sides vanish. If
$L\not\le G$ the compact map $C^G_L$ and all the coefficients $b(G,L,K,H)$
are zero.

`matrix_change` sums over $L$ and interchanges the two finite sums. For
$K\le H$, `ProductLaw` turns the coefficient of the term at $H$ into $d(G,H)$.
For $K\not\le H$ the compact map $D^H_K$ is zero. This is `MatrixChange` for
$t_{LK}=d(L,K)\,\mathrm{ct}_{LK}$ and the test maps
$q_{GH}=d(G,H)\,\mathrm{test}_{GH}(Q_{GH})$.

The main theorem takes the first assertion from `sections_eq`. The ordinary
descent hypothesis is `OrdinaryChange` for the same test maps $q_{GH}$. The
matrix case of `compactThetaTransport` gives
$p\theta_G(x)=\sum_H\eta_H(d(G,H)\,\mathrm{ct}_{GH}x)$, and linearity of
$\eta_H$ gives the stated formula.
