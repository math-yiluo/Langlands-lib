# Adjoining coordinates indexed by pairs of opposite roots

`RootSigns` records the permutation of the pairs and the sign of the
preimage of each positive root. This is the information used in the
inversion products that enter the comparison of the absolute pairing of
Mœglin–Waldspurger I.6.3(13). The construction works on a finite set of
pairs with any commutative coefficient group $K$ acted on by $G$.

Let $J(g)$ be the set of inversions. The auxiliary action is
$(g a)_i=g(a_{g^{-1}i})$, without the signs. `Coordinates` uses coroots
$\lambda_i$ and roots $\alpha_i$ annihilated by the differential in the
respective degrees. They transform by permutation and inversion at the
specified signs. For `Coordinates.enlarge` the two extra terms are

$$
 L_g(a)=\prod_{i\in J(g)}\lambda_i((g a)_i)^{-1},\qquad
 R_g(v)_i=\begin{cases}\alpha_i(gv)^{-1}&i\in J(g),\\1&\text{otherwise}.\end{cases}
$$

The action laws follow by reindexing the first product and checking both
terms for the four possible sign combinations. In particular two sign
changes cancel. The regularity predicate tests the original and auxiliary
cochains separately.

For a cycle $(u,v)$ the values $\alpha_i(v)$ are unchanged upon replacing
$v$ by $gv$. Suppose positive values $t_i$ transport to $t_i/\alpha_i(v)$
at inversions and to $t_i$ elsewhere. Then the opposite values
$a_i=t_i/\alpha_i(v)$ transport to $t_i$ at inversions and to $a_i$
elsewhere. Thus $(g a)R_g(v)=a$. Under the two regularity conditions,
`pointLift` gives a [lift of the point](WeylEnlargement.md).
`pointLift_apply` computes the cochain after removing the extra point as

$$
 \left(u_g\prod_{i\in J(g)}\lambda_i(t_i),\ R_g(v)\right).
$$
