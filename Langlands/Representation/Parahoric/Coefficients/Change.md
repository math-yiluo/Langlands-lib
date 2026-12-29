# Changing the two outside factors

Fix `ι : L →* G`, a continuous middle map, and pairs `D = (U,V)` and
`E = (U',V')` for it. In `Langlands.Parahoric.Coefficients` assume that
$G$ is profinite of invertible pro-order over the field $k$. For the
isomorphisms require `D.IsProduct` and `E.IsProduct`, so both pairs have
closed factors and bijective product maps. Use `Pair.Compatible` in full.
For $A=U,V$ require $A=(A\cap U')(A\cap V')$, and for $A=U',V'$ require
$A=(A\cap U)(A\cap V)$. Inversion gives the reverse factorizations too.

Write $P,Q,P',Q'$ for the respective normalized averages. The ordered
restriction images are $\operatorname{im}(PQ)$ and
$\operatorname{im}(P'Q')$. On every smooth module `changeRes` sends $x$
in the first image to $P'x$. On a vector $t$ in the full module this gives

$$P'PQt=P'Q'Qt.$$

Indeed insert $Q'$ between $P$ and $Q$, then remove $P$ between $P'$ and
$Q'$ (`change_avg`, `changeRes_project`). This defines a natural middle
group map. If $P'x=0$, then $Qx=QP'Px=0$ by the reverse factorization of
$U'$ and $Px=x$. Now `avg_injective_on_product` gives $x=0$. For a vector
$z$ in the second image, $Q'Qz=Q'z$ by the reverse factorization of $V$
and $P'z=z$. Thus the comparison sends $PQz$ to $P'Q'z$
(`changeMap_project_image`). The ordered product $P'Q'$ is bijective on
its own image by `resOp_bijective`, proving surjectivity and giving the
inverse formula `changeRes_inv_apply`.

Assume also $L$ profinite of invertible pro-order. For a genuine Iwahori
Levi, compactness follows from closedness and invertible pro-order from
`Compact.InvertibleProOrder.subgroup`. `changeInd` is the isomorphism
of right adjoints obtained from the change of restriction in the reverse
direction. The right adjunction and its counit formula turn the restriction
calculation into `changeInd_apply`. The new function at $g$ is the average
of $x(v'g)$ over $v'\in V'$. Equivalently, evaluate $Q'\rho(g)x$ at $1$
for the right translation representation $\rho$.

Before passing to the standard images, `changeSource` averages $f(ug)$
over $u\in U$. The standard operator for `E` after this map equals the
standard operator for `D` followed by the comparison (`changeInd_onto`).
At $g$, the two sides are obtained by applying

$$PP'Q'=PQQ'$$

to $\rho(g)f$ and evaluating at $1$. Insert $P'$ between $P$ and $Q$ on
the right and remove $Q$ between $P'$ and $Q'$ (`change_standard_avg`).

The formula corresponds to Dat, *Finitude pour les représentations lisses
de groupes p-adiques*, `dat-math-0607405-v1`, Lemme 2.8, p. 7, leading
to Corollaire 2.9, p. 8. Dat assumes a common pro-$p$ subgroup built with
an open normal middle subgroup and inverts $p$. Compare Crisp–Meir–Onn,
*A variant of Harish-Chandra functors*, `crisp-meir-onn-1607-04486-v1`,
Theorem 2.15(4), p. 10 and proof p. 11, for virtual decompositions over
$\mathbb C$. The argument here uses bijectivity on the ordered image for
genuine product decompositions, and requires no splitting field.
