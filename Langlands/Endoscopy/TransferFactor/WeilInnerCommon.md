# A common torus for three relative cocycles

`Weil.Inner.pair_mul` gives a criterion for multiplying relative
Tate–Nakayama values in Langlands–Shelstad (1987), Lemma 4.1.A, p. 29.
The paper maps the three pairwise quotients into a single torus. Here
the maps go from a common torus to the three quotients.

Take three cochains $x_i$ in the $K$-points of tori $T_i$ over the
nonarchimedean local field $F$, with $K$ a separable closure of $F$.
For maps $l_{ij}:T_i\to U_{ij}$ and $r_{ij}:T_j\to U_{ij}$, `PairValue`
requires that $l_{ij}(x_i)^{-1}r_{ij}(x_j)$ be a locally constant
cocycle with the specified pairing value. The $x_i$ need neither
property individually. On $S=T_1\times T_2\times T_3$ the three
difference maps $f_{ij}=r_{ij}\operatorname{pr}_j-l_{ij}\operatorname{pr}_i$
send the triple of cochains to exactly these cocycles. `pair_projected`
expresses each such condition as `HasProjectedValue`.

For any three maps out of $S$, `common_quotient` uses
`Rigid.exists_pointQuotient` to construct $p:S\to V$ killing their
common kernel on $K$-points. Each map factors as $f_{ij}=a_{ij}p$.
`descend_point_map` first obtains a factorization over $K$ by the
character lattice construction. Every cocharacter of $V$ lifts through
$p$ after multiplication by a positive integer. Thus the map on
cocharacters induced by the factorization is Galois equivariant by
torsion freeness, giving the factorization over $F$.

In `projected_mul` the three $a_{ij}$ detect equality on the image of
$p$ on $K$-points. The cocycle law and local constancy therefore pass
from the three projections to the cochain in $V$. For each cocharacter
$z$ of $V$, choose $\nu$ with $p_*\nu=nz$, $n>0$. The dual hypothesis
applies to $m_{ij}=(a_{ij})_*z$ since $nm_{ij}=(f_{ij})_*\nu$. This gives
$$
a_{12}^*s_{12}\,a_{23}^*s_{23}=a_{13}^*s_{13}
$$
on all cocharacters of $V$. Functoriality (`projected_pullback`) and
multiplicativity of local torus duality give the pairing identity.
