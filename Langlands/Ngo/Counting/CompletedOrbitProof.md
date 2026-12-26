# Proof of the completed orbit and conjugation test

`Langlands.Ngo.Counting.completedOrbit` proves `CompletedOrbitStatement`, a geometric step in the local comparison of Ngô §8.2. The transporter is treated as a scheme for a general left action. The argument uses the pullback calculation `GroupScheme.isPullback_pullback_comp` from `ConjugacyTransporter` and adapts the translation construction there to the stabilizer of a section.

## Existence over a separably closed extension

The identification of $T$ with the fibre group of the action at $x$ gives a representation of the stabilizer as a subgroup of $G$. In `represents`, the isomorphism for base change along the identity identifies the fibre inclusion on arbitrary test schemes with the stabilizer functor evaluated there.

Let $o_x:G\to Z$ be the orbit map and let $R=y\times_ZG$ be the transporter. Given $g$ over a field extension $E/F$ with $gx=y$, translation gives an isomorphism over $W=\operatorname{Spec} E$
$$W\times T\simeq W\times R,\qquad a\longmapsto ga.$$
The inverse exists by the stabilizer calculation applied to $g^{-1}p$ for the universal transporter $p$. The two composites are identities by the group laws. This makes the projection of the transporter over $W$ smooth because $T$ is smooth. Smoothness descends along the faithfully flat quasi-compact map $W\to\operatorname{Spec} F$.

The point $g$ witnesses nonemptiness of $R$. Its base change to any separably closed extension $K$ is still nonempty by surjectivity of the projection to $R$. The density theorem `hasDenseRationalPoints_of_smooth_of_isSepClosed` gives a $K$-point and composition with the second pullback projection produces the required $p\in G(K)$.

Apply this calculation first from $K$ to the canonical separable closure. `completedAction` gives a periodic completed transporter from the resulting point. In the other direction start with an arbitrary point over the completed field $L$ and apply the calculation directly with target $K$.

## Compatibility of conjugations

Over $\operatorname{Spec}K\times_F\operatorname{Spec}L$ the difference $g^{-1}p$ lies in the stabilizer. It commutes with every pulled-back stabilizer element $h$, since both factor through the commutative group $T$. Hence $php^{-1}=ghg^{-1}$ on the product. Each projection is an epimorphism by flatness and surjectivity. Equality with a given rational element $d$ can therefore be tested on the product for either field. This proves the equivalence in the statement without choosing embeddings into a common field.
