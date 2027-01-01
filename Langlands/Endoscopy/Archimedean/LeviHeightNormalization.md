# Weyl normalization of real twisted Levi heights

`LeviHeightNormalizationStatement` is a variant of the lemma in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, IV.1.1, pp. 425–426, part (i). It treats **any** real twisted Levi and describes the exact ambiguity in conditions (a), (b) and (c). The source uses minimality to get uniqueness from a fixed space calculation. This statement leaves the fixed space explicit. It does not assert the root determinant formula of part (ii).

Let $A$ be a twisted Levi space with ordinary Levi $M$, inclusion $i$ and origin $z_A$ in the component of $\theta$ over $\mathbb R$. Assume finite geometric outer order. Choose split centers $C$ of the restricted twist and $E$ of the ambient twist. The character prescription `IsHeightMap` defines a unique linear projection $P$ from $C$-parameters to $E$-parameters, and $P$ is surjective. Let $a,h$ be the respective group heights and put $H(t)=b+h(t)$ for an arbitrary ambient constant $b$.

`IsNormalizedLeviHeight` describes a function $F$ on $M(\mathbb R)$ interpreted as the height at $i(x)z_A$ in left coordinates. The three conditions are

* $F(xz)=a(x)+F(z)$,
* $P F(x)=H(i(x)z_A)$,
* $F(z)=p_g F(x)$ if $i(z)z_A=g i(x)z_A\theta(g)^{-1}$ for a rational normalizer $g$ and $p_g$ is the linear parameter map of its Weyl coset.

Such a function exists. Given any one solution $F$, another function $K$ is a solution exactly when $K(x)=F(x)+v$ for a single vector $v$ satisfying `IsLeviHeightShift`, meaning $P v=0$ and $p_g v=v$ for every rational normalizer. Thus triviality of this fixed kernel gives uniqueness.

The existence claim comes from lifting $H(z_A)$ under $P$ and averaging the possible values at the origin under the finite rational Weyl group. The affine term comes from `LeviHeightTransportStatement`. The comparison of two solutions follows by subtracting their three identities, as in the last paragraph of the proof on p. 426.
