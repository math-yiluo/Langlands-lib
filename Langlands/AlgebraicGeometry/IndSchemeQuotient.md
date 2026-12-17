# Quotient maps on geometric points

Let $K$ be an algebraically closed field and let $F,G$ be functors on commutative $K$-algebras equipped with ind-scheme presentations. A natural transformation $\alpha:F\to G$ has `HasSmoothLocalLifts` if, for each $x\in G(A)$, there is a smooth surjective morphism $\operatorname{Spec} B\to\operatorname{Spec} A$ of affine tests such that the pullback of $x$ lies in the image of $\alpha_B$.

`GeometricQuotientStatement` asserts that under this hypothesis $\alpha_K:F(K)\to G(K)$ is a quotient map for `geometricTopology` on the two presentations. Thus it is surjective and a subset of $G(K)$ is open exactly when its preimage in $F(K)$ is open. Neither presentation needs finite type stages.

This criterion isolates the topological step in passing to components of a map of local Picard functors as in Ngô, §3.9.1. Its geometric input is that smooth maps are open and that nonempty opens in fibres locally of finite type over $K$ contain $K$-points.
