# Returning a centralizer position to the original apartment

`LeadingHeightMotionStatement` takes paired ambient charts of $G$ with a common original transport $t$ and normalization by words. They restrict to charts of a subgroup $M$ on roots $S$, used as the original Levi. Paired geometric transporters $g$ in $M$ give changed ambient charts with common transport $s$. The latter restrict to charts of a subgroup $H$, used as the leading centralizer, with transport $u$ restricted from $s$. Each of the original charts of $G,M$ and the charts of $H$ has torus containing a maximal split torus of the respective group. The metric is invariant for $t$, and the Waldspurger prime bound is assumed.

In each field take $n$ carrying an admissible position $v$ to $w$ across the change of chart, with $w$ admissible for $s$ at the same depth $d$. Then one can choose an element $l_0$ of the rational points of $M$ in each field. Consider any pair of rational moves $m$ of $H$ from $w$ to a common $u$-admissible position $w'$ at depth $d$. There is a common $t$-admissible position $v'$ at that depth, a common $c$ in the fixed central space of $M$ and a common $b_0$ in that of $G$, with `HeightMotion` in each field. Writing $i$ and $a$ for the inclusions of $M$ and $H$, this means

$$
 a(m)n=i(l)y,\qquad y\colon v\longmapsto v',\qquad
 H_M(l)-H_M(l_0)=\operatorname{eval}_M(c),\qquad
 H_G(y)=\operatorname{eval}_G(b_0).
$$

Here $l,y$ are rational and the motion by $y$ is within the original chart. The elements $l_0$ are fixed before the choice of $w'$ and the moves $m$.

This is an auxiliary form of the factorization in Waldspurger, *Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*, §6.9, p. 1809, (17), adapted to geometric transporters. The changed position can be returned to the original apartment using a move in $M$. For a character of $M$, the displacement measured by `CarriesTo` includes the valuation of that character on $g$. Subtraction of the height of a reference move removes this term simultaneously for every second position. The resulting differences are the quantities compared here. A fixed translation of every vertex of an Arthur family preserves its hull volume. The central height of $y$ is kept separately for use with height distributions on translated compact cosets.
