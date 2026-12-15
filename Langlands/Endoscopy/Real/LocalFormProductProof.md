# Cancelling the stable product for one family

`Langlands.Endoscopy.Real.localFormProduct` proves
[`LocalFormProductStatement`](LocalFormProduct.md). It gives the equation
$c b^{|A|}=1$ for one of the two globalizations in the proof of AGIKMS,
Lemma E.3.1 (arXiv:2410.13504v3, pp. 197–199, especially the scalar equation
on p. 199, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
There $c=c(\phi)$, $b=c(\phi_{\rm gen})$ and $|A|=d-1+i$ for the chosen
field. The product identity and the local comparisons are hypotheses.

Write $G$ for each stable form on its space of available tests. Take the
witness $x$ at the distinguished place $u$. Apply `Classical.axiomOfChoice`
to the auxiliary and finite witnesses in `LocalIdentities` separately.
This gives tests $y_a$ and $z_s$ in the respective local spaces with every
stable value nonzero. By `Finset.prod_ne_zero_iff` and `mul_ne_zero`,

$$
 P = G_u(x)\left(\prod_{a\in A} G_a(y_a)\right)
           \left(\prod_{s\in S} G_s(z_s)\right) \ne 0.
$$

Evaluate `ProductIdentity` on this tuple. Substituting the local equalities
and evaluating the scalar multiples of linear maps gives $cG_u(x)$ at $u$,
$bG_a(y_a)$ at each auxiliary place and $G_s(z_s)$ at each finite place
on the twisted side. `Finset.prod_mul_distrib` separates the auxiliary
scalars, whose product is $b^{|A|}$ by `Finset.prod_const` and
`Finset.card_univ`. Regrouping gives $(c b^{|A|})P=P$. Write the right
side as $1P$ and cancel $P$ with `mul_right_cancel₀`.

Either indexed product may be empty, in which case it equals one. In
particular, when $A$ is empty the equation gives $c=1$ for arbitrary $b$.
