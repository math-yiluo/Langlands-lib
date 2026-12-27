# Transport of the geometric twisted centre

Work over an algebraically closed field with affine locally finite type groups $G,H$ equipped with split pinnings $p,q$. Let $E:G\to H$ be an isomorphism. `Aligns` means that $\operatorname{Int}(g)\circ E$ is induced by an isomorphism of the pinnings. `CentralTransportStatement` asserts that a correction $g$ exists and that the ratio $gh^{-1}$ of any two such corrections is central.

Let $\alpha,\beta$ be the chart automorphisms on $G,H$. A comparison with left coordinate map $x\mapsto E(x)s$ respects the right actions when
$$
E\circ\alpha=\operatorname{Int}(s)\circ\beta\circ E.
$$
For each aligning $g$, the formula
$$
x\longmapsto g\,E(x)s\,\beta(g)^{-1}
$$
gives a bijection on the fibres of pinning-preserving elements (`Origins`). A unique bijection on their central conjugacy classes (`Centre`) is induced by this formula for every such $g$. This simultaneous condition on the quotient map is `Carries`.

Replacing $(E,s)$ by $(\operatorname{Int}(v)\circ E,vs\beta(v)^{-1})$ leaves the quotient map valid. For a second comparison $(D,t)$ the composite quotient map satisfies `Carries` for $(D\circ E,D(s)t)$. These assertions concern geometric points.

For $E$ the identity and $s=1$ this is transport between pinnings in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.2, p. 4. The form with two possibly different groups is derived by composing a two-sided comparison with this change of pinning, as needed for the component maps of I.1.11, p. 16.
