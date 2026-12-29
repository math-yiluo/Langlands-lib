# Weighted transfer products in a tower

Let $W\xrightarrow{q}H\xrightarrow{p}G$ be group homomorphisms. Choose
sections $s$ of $p q$ and $t$ of the restriction
$u:\ker(p q)\to\ker p$ of $q$. `innerQuotient_surjective` gives the
surjectivity of $u$ when $q$ is surjective. `innerKernel` is the inclusion
$j:\ker u\to\ker q$ given by forgetting the intermediate subgroup.

`quotientCoordinates` writes $h\in H$ uniquely as $b q(s(g))$ with
$g=p(h)$ and $b\in\ker p$. `composite` is the normalized section $r$ of
$q$ sending this element to $t(b)s(g)$. Write $k_s(g,x)=s(g)x s(gp(q(x)))^{-1}$
as in [the section calculation](SectionTransfer.md). Right multiplication
by $q(x)$ changes coordinates to $(gp(q(x)),b\,u(k_s(g,x)))$. Substitution
and cancellation give `composite_factor`,
$$
 k_r(b q(s(g)),x)= j\big(k_t(b,k_s(g,x))\big).
$$

For finite groups $G,H$ and any family $f_g:\ker q\to A$ with $A$
abelian, `prod_composite_factor` gives
$$
 \prod_{h\in H} f_{p(h)}(k_r(h,x))
   =\prod_{g\in G}\operatorname{Ver}(f_g\circ j)(k_s(g,x)),
$$
where the transfer on the right is from $\ker(pq)$ to $\ker u$.
The proof reindexes by `quotientCoordinates` and applies `transfer_factor`
to each inner product. The formula allows weights from a lattice on which
the action of $H$ factors through $G$.
