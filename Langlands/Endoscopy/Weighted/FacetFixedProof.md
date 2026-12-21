# Upper endpoints in the fixed apartment

`fixedGeometry` proves [FixedGeometryStatement](FacetFixed.md) by combining
`fixedEndpoint` with [nearbyStep](FacetNearbyProof.md). The moves are
motivated by Waldspurger, *Endoscopie et changement de caractéristique*,
§2.4, Lemmas 2.4.1–2, pp. 20–22, and §2.10, proof of Lemma 2.10.2, p. 28
(`waldspurger-endoscopie-changement-caracteristique-preprint`, SHA-256
`17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`).
For the full arrangement of split grid walls, the proof first maximizes
depth in the split apartment and then descends the maximum by averaging.

## The split maximum

Use [endpointGrid](FacetEndpointProof.md) for `cuts R` with the depth
cut `none` distinguished. It supplies an integer $L>0$ depending only on
the family of forms. Given a positive splitting denominator $e$ and
an admissible starting pair $(v,d)$, take the maximizing vertex $(z,s)$
in its closed cell. Thus $Les$ is integral and $d\le s$ by reflexivity.
The denominator $Le$ works for every field, transport and starting pair
in the statement.

Write $p$ for the residue characteristic. Under `WaldspurgerGood`, the
rank bound and $p\nmid e$, [tameVertex](FacetVertexProof.md) gives
$s\in\mathbb Z_{(p)}$ and a position $u$ integral at $p$ on every
character, with $u(\alpha)=z(\alpha)$ on $R$. Hence $(u,s)$ has exactly
the same cuts as $(z,s)$.

## Averaging the displacement

Let $H$ be the finite subgroup consisting of the weights of the transport.
The rank bound gives $\operatorname{rank} X+2\le p$, so applying
[not_dvd_card_of_lattice](JointAction.md) to the inclusion of $H$ into the
automorphisms of $X$ gives $p\nmid |H|$. In `fixed_of_split` set

$$
m(\chi)=\frac{1}{|H|}\sum_{g\in H}(u-v)(g\chi),\qquad w=v+m.
$$

Right multiplication permutes the summands, so $m(g\chi)=m(\chi)$ for
all $g\in H$. Adding $m$ to $v$ preserves the affine fixed equations on
roots. The denominator lemmas in [FacetVertex](FacetVertex.md) show that
$w$ remains integral at $p$ on all characters.

To check a root cut, choose an operator with weight $g$, sending $\alpha$
to $\beta$ with shift $c$. The starting equation is
$v(\beta)+c=v(\alpha)$. Translation by $-c$ preserves closed incidence
because $c$ belongs to the grid. Applied to the cut at $\beta$, this gives
closed incidence from $d-v(\alpha)$ to

$$
s-u(\beta)-c=s-v(\alpha)-(u-v)(g\alpha).
$$

This is `cutClosure_weight`. For each wall, `cutClosure_mean` sums the
corresponding weak inequalities over $H$ and divides by $|H|$, giving
closed incidence to $s-w(\alpha)$. The depth cut stays at $s$, so the
admissible pair $(w,s)$ retains the upper bound over the whole split
closed cell.

## Approximation inside the starting cell

For $b<s$, take $0<\delta<1$ integral at $p$ and sufficiently small that
$\delta d+(1-\delta)s>b$. This follows by continuity and
`exists_pos_primeDen` from [FacetNearbyProof](FacetNearbyProof.md).
The pair $\delta(v,d)+(1-\delta)(w,s)$ remains admissible by the affine
equations and closure of $\mathbb Z_{(p)}$ under arithmetic operations
of addition, subtraction and multiplication. For each cut, both endpoints
respect the starting weak comparisons with every grid wall. A strict
comparison at the starting point remains strict at the interpolated point
since its starting weight is positive. These two facts give both directions
of incidence in `cutClosure_mix`, hence `SameCell`. This proves the
approximation clause even for a boundary maximum.
