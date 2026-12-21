# Proof of the orbit-sum fibre classification

`classicalOrbitFibre` proves `ClassicalOrbitFibreStatement` by coordinates.
Each action in `Form` squares to the identity, so each label is fixed.
A fixed member of the fibre of $z$ must equal $z$. It remains to identify
all moving members and decide when their sum can be positive.

The identity action moves nothing. Under the last-coordinate sign change,
a moving positive coroot is $e_i\pm e_j$ with $j$ last. Its sum with its
image is $2e_i$, which determines the pair and cannot be a type D coroot.

For negative reversal let $i^*$ denote the reversed coordinate and put
$p_i=e_i-e_{i^*}$. A moving coroot $e_i-e_j$ has label $p_i-p_j$.
The map $i\mapsto p_i$ is injective, including the possible middle index.
If $p_i-p_j=p_u-p_v$, matching $i=u$ or $j=v$ identifies the two coroots,
while $i=v^*$ or $j=u^*$ identifies one with the other's image. If all
four matches fail, evaluation at $i$ and $j$ forces both to be middle
indices, contrary to $i<j$. This proves uniqueness of the moving pair.

A fixed positive coroot is $p_u$ with $u<u^*$. In even dimension the
indicator of the first half of the coordinates pairs to $1$ or $-1$ with
every $p_i$. Thus $p_i-p_j$ cannot equal $p_u$. In odd dimension the
middle index $m$ satisfies $m=m^*$ and $u<m$. The positive coroot
$e_u-e_m$ is exchanged with $e_m-e_{u^*}$, giving exactly the required sum.

Finally `L.Standard` gives positivity of the partner of each moving
member. The preceding uniqueness and overlap tests then identify the
whole filtered finite set with the stated singleton, pair or triple.
