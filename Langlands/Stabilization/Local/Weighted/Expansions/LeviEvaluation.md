# Evaluation at the identity of the larger Levi

`LeviEvaluationStatement` specializes translated evaluation to the
two inductions of Mœglin–Waldspurger, vol. 1, III.2.4, pp. 329–330,
especially (4). Here $P$ denotes the ambient parabolic, $M$ its Levi,
and $B$ the open subgroup corresponding to the product of the ambient
center and the smaller Levi. Let $r:P\to M$ be the continuous projection
and $\rho$ a smooth representation of $B$. The action
`leviInducingAction` is smooth induction from $B$ to $M$, pulled back
by $r$ and multiplied by the smooth character $\chi$ on $P$. Thus $\chi$
can include the positive square root of the parabolic modulus. Both
inductions use left covariance and right translation.

Suppose $H=P i(G)$ with $P$ closed and $P\backslash H$ compact, under
the topological hypotheses of `InductionFibreStatement`. Write
$t_j=p_j i(s_j)$, $Q_j=i^{-1}(t_j^{-1}Pt_j)$, and assume the images
$r(p_j)$ form a full set of representatives for $B\backslash M$ indexed
by a finite set. The first conclusion is bijectivity of evaluation at
these representatives on the inducing space. Assume also that for
$q\in Q_j$ and $a=t_j i(q)t_j^{-1}$ one has $r(a)\in B$ and
$\sigma_j(q)=\chi(a)\rho(r(a))$. This specifies the smaller inducing
actions with their normalizations.

The second conclusion is a unique $G$-equivariant linear equivalence to
the finite product of the smaller induced spaces with formula
$$
(R F)_j(g)= F(t_j i(g))(1).
$$
For (4), $t_j$ runs over the indicated powers of $\gamma$. The result
requires the coset and action identities as inputs. Compatibility with
the normalized intertwining operators is a separate issue.
