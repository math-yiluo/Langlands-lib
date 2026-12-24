# Detecting the simply connected image on a real maximal torus

The frame condition in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.11, uses the image of the simply connected cover in ambient first cohomology. This module derives a way to detect that condition on a maximal torus. It uses the actual tori and morphisms in `AlgebraicFundamentalGroup.Choice`.

Let $G$ be connected reductive over $\mathbb R$, let $i:T\hookrightarrow G$ be a maximal torus and write $\pi:C\to G$ for the simply connected cover of the derived group followed by inclusion. Let $T_{\rm sc}=C\times_G T$, a torus by `derivedCoverMaximalTorusPreimage`. The subgroup `torusImage` is the image of $H^1(\mathbb R,T_{\rm sc})$ in $H^1(\mathbb R,T)$. The theorem `mem_torusImage` identifies this subgroup with the inverse image under $i_*$ of the pointed image of $H^1(\mathbb R,C)$ in $H^1(\mathbb R,G)$.

The direct implication is functoriality for the pullback square. For the converse take cocycles $r$ in $T$ and $c$ in $C$ related by
$$
 i(r_\sigma)=g^{-1}\pi(c_\sigma)\sigma(g).
$$
The product of the derived group and $T$ surjects onto $G$. Lifting geometric points along this product and then along the cover gives $g=\pi(v)i(t)$ by `cover_mul_torus`. Consequently $v^{-1}c_\sigma\sigma(v)$ and $t r_\sigma\sigma(t)^{-1}$ have the same image in $G$. The pullback supplies a point of $T_{\rm sc}$ for each $\sigma$. These points form a cocycle because their projection to $C$ does and the projection is injective. The absolute Galois group of $\mathbb R$ is discrete, so this cocycle is locally constant. Its torus projection represents the class of $r$.
