# Topological Jordan decomposition for a twisted realization

`Langlands.Endoscopy.Weighted.twistedJordan` proves
[`TwistedJordanStatement`](TwistedJordan.md). The proof adapts the power
sequences in
[`KPIntegralJordanDecomposition`](../../Covering/KazhdanPatterson/KPIntegralJordanDecomposition.md)
to a single open subgroup of topologically unipotent elements. It uses the
ambient group lemmas `IsTopologicalJordanDecomposition.tendsto_part` and
`IsTopologicalJordanDecomposition.unique` from that module.

## Constructing the factors in the overgroup

Write $x=j(\delta)$ and let $U$ be the given open subgroup of $H$.
Compactness of the closure of the cyclic group gives a cluster point $a$
of the sequence $x^n$. The open coset $Ua$ contains $x^b$ and $x^c$ with
$b<c$, so $x^{c-b}\in U$. Write $c-b=p^k m$ with $m>0$ prime to $p$.
Then $x^m$ is topologically unipotent, since its iterated $p$-th powers
starting at step $k$ are the iterates of an element of $U$.

Choose a cluster point $s$ of
$$v_j=x^{p^{\varphi(m)j}}.$$
The centralizer of $x$ is closed, so $s$ commutes with $x$. The powers
$v_j^m$ tend to $1$ because $\varphi(m)>0$. Continuity gives $s^m$ as a
cluster point of these powers, hence $s^m=1$ by the Hausdorff hypothesis.

The key observation in `residual_mem` is that if $J$ is a closed subgroup
containing $x^m$, then $s^{-1}x\in J$. Indeed, Euler's congruence gives
$p^{\varphi(m)j}=1+m t_j$ with $t_j\geq 0$. Thus $v_j^{-1}x=(x^m)^{-t_j}$
lies in $J$, and the condition $z^{-1}x\in J$ is closed in $z$.

Apply this observation to $x^{p^k}$, its corresponding cluster point
$s^{p^k}$ and the closed subgroup $U$. It gives
$$ (s^{-1}x)^{p^k}=(s^{p^k})^{-1}x^{p^k}\in U. $$
Shifting the iterates again shows that $y=s^{-1}x$ is topologically
unipotent. This proves existence of the commuting decomposition $x=sy$.

## Closed subgroups and descent

For any such decomposition take $m>0$ prime to $p$ with $s^m=1$.
If $y\in J$ then $x^m=y^m\in J$. Conversely, suppose $x^n\in J$ for
some $n>0$ prime to $p$. Then $x^{mn}\in J$ and $s^{mn}=1$. By
`tendsto_part`, the sequence above with $mn$ in place of $m$ converges
to $s$. Applying `residual_mem` with that exponent gives $y\in J$.

Apply the criterion to $J=i(G)$, closed by the embedding hypothesis.
The assumed power in $i(G)$ gives $y=i(u)$. Set $\eta=u^{-1}\delta$,
so that $j(\eta)=s$. The map $j$ is injective because any two twisted
points differ by a left translation, and equality of their images forces
the translating element to have image $1$ under $i$. Thus the two ambient
product equalities give $\delta=u\eta=\eta u$. The embedding reflects
convergence of the iterated powers of $u$.

For any twisted decomposition, uniqueness follows from ambient uniqueness
and injectivity of both maps. Conjugation by $g$ acts on the images by the
continuous automorphism $z\mapsto i(g)^{-1}z i(g)$, preserving the
factorization, commutation, finite exponent and convergence. Uniqueness
then forces every element stabilizing $\delta$ to stabilize both factors.
The converse follows by multiplying the factors. Finally, the image of
every closed subgroup $K$ of $G$ is closed in $H$, so the same criterion
for $J=i(K)$ detects exactly when $u\in K$.
