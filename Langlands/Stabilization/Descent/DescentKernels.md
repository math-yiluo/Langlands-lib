# Kernel orders in the comparison of descent factors

`DescentKernelsStatement` is the group calculation in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VI.6.10 (12)–(13),
printed pp. 723–726. The normalization of `iLevi` is that in VI.6.2, p. 706.

Take ambient and Levi endoscopic data $D,E$ for twisted matrix groups over
the same group with topology. In `CentreDiagram`, $H$ is an abelian model of
`fixedH E`, and `ambient` embeds `fixedH D` as $G'\le H$. Write $G$ and $M$
for the images of the intersections of the two endoscopic fixed centres with
their respective original fixed centres. Require $G\le M$. Then `vertical`
is induced by inclusion,

$$M/G\longrightarrow H/G'.$$

At each index $v$ in the finite set $V$, `LocalCentreDiagram` uses a common
abelian group $H_v$ for the fixed centre of the smallest local endoscopic
Levi (the Levi chosen using the semisimple centralizer on p. 720). Write
$M_v,R_v,L_v,Z_v$ for its subgroups representing the fixed centres of the
endoscopic Levi $M'$, the intermediate Levi in the auxiliary sum, the Levi
after local induction and the common upper Levi in (4), respectively. The
inclusions are $Z_v\le R_v\cap L_v$ and $R_v\le M_v$. The local map
`branch` is the pair of quotient projections

$$\widehat\iota_v\colon M_v/Z_v\longrightarrow M_v/R_v\times H_v/L_v.$$

The localizations $H\to M_v$ send $G'$ into $Z_v$, inducing `diagonal`
from $H/G'$ to $\prod_v M_v/Z_v$. Write $C$ for `common`, the intersection
in $H$ of the preimages of the $Z_v$. The source groups $X_v,Y_v$ of the
local vertical maps $p_v,q_v$ (`first`, `second`) model the two twisted
relative centres in the top right of the diagram on p. 725. These groups
and homomorphisms are supplied. Assume a map
$d\colon M/G\to\prod_v(X_v\times Y_v)$, modeling $\widehat D$, for which

$$\left(\prod_v(p_v\times q_v)\right)d =
 \left(\prod_v\widehat\iota_v\right)\mathrm{diagonal}\,\mathrm{vertical}.$$

Assume $D$ elliptic, `barredCentreOrder E` nonzero, and `vertical`,
`diagonal` and $d$ surjective. Then the local kernel orders are
$k_v=[R_v\cap L_v:Z_v]$, the inverse order of the vertical kernel is
$i_{M'}(G,D)$ (`iLevi D E`), and the diagonal kernel order is $[C:G']$.
The comparison is

$$|\ker d|^{-1}\prod_v\left(|\ker p_v|^{-1}|\ker q_v|^{-1}\right)
 = i_{M'}(G,D) [C:G']^{-1}\prod_v k_v^{-1}.$$

All indices and kernel orders use zero for an infinite cardinal and the
inverse of zero is zero in $\mathbb Q$. This allows the calculation without
further finiteness assumptions. The geometric construction of the diagram,
its surjectivities and the isomorphism criterion for the real map $D$ of
VI.6.10 are separate from this kernel identity.
