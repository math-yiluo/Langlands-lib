# Rational spaces spanning geometric root lines

`RationalRootSpace ρ R W` packages the data for comparing the two forms on root spaces in Appendix D.3 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin (arXiv:2410.13504v3, pp. 185–187). In the application the character lattices of related tori are identified, while the two groups and their root sets can differ. This definition records the identification explicitly and allows a subset of the roots.

Over an extension $K/F$ of characteristic zero, take the following data.

* A connected reductive group over $K$ with split maximal torus, inclusion $i$ and root datum $D$. An additive equivalence $e$ from $X$ to the character lattice intertwines $\rho$ with the given Galois action there. Every element of $R$ maps to a root.
* A symmetric invariant bilinear form $\beta$ on the geometric Lie algebra that separates on the left. For every $\sigma\in\operatorname{Aut}_F K$ there is an additive automorphism preserving brackets, carrying the weight space for $e\alpha$ into that for $e(\rho(\sigma)\alpha)$ on $R$, and transforming the pairing by $\sigma$. The definition imposes these identities individually, without a composition law on the automorphisms.
* An injective $F$-linear map $u$ from $W$ to that Lie algebra, with pointwise fixed image spanning precisely the sum of the weight spaces for $e(R)$ over $K$.

For such data $M$, `M.Canonical Q` is `IsBracketRootForm` for the image root set and $u$. This specifies the orthogonal sum by the brackets on opposite components. `M.Restriction q` says $2q(w)=\beta(u(w),u(w))$ after extension to $K$. `M.Lengths b` says $b_\alpha=\beta(H_{e\alpha},H_{e\alpha})/2$ on $R$ with values in $K^\times$. These predicates allow independent choices of coordinates in the two Lie algebras. Stability and closure of $R$ under negation, when needed, are separate hypotheses.
