# Central translation on ordinary class labels

The general-position comparison in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.4.5, pp. 304–305 and II.4.8, p. 309 uses the same central shift on points and on orbital distributions. `OrbitalTranslation.Rational.LabelSpace` is an internal criterion for realizing this compatibility on the ordinary side.

Fix the rational orbital integral realization `A` of `OrbitalPullback`, with representatives $p_i$, chart, group measure and twisting character $\omega$. A continuous homomorphism $z$ from a parameter group $T$ takes central values. Assume `P.IsTopological` for the twisted space. The left and right actions are jointly continuous, and at every point $x$ the orbit maps $g\mapsto gx$ and $g\mapsto xg$ from $G$ to the point space are open. A chosen regular locus is exactly the union of the conjugacy classes of the representatives, and each $z(t)$ carries it into itself. This is a hypothesis on the locus used to index the ordinary tests. It need not be the locus of regularity in a larger ambient group.

A quotient map $\pi$ on the entire point space is conjugacy invariant and gives the label $q(i)=\pi(p_i)$. Central translation preserves equality of images. Thus
$$t\cdot\pi(x)=\pi(z(t)x)$$
is well defined. `action` uses a section of the quotient map. `action_apply` removes the section and gives the identity and multiplication laws by surjectivity. For locally compact $T$, the product of the identity on $T$ with the quotient map is a quotient map. Pulling the action back along this product proves joint continuity.

The chart has locally constant, compactly supported tests and is preserved under translation. For each conjugate match of $z(t)p_i$ with $p_j$ assume `Orbit.Transport`, including equality of the scales and transport of subgroup measures. `coverage` applies stability at $t$ and $t^{-1}$ to get coverage in both directions. For a locally compact, second countable group with the given Haar measure and locally compact $T$, `translations` applies `Rational.translation` to these data. It obtains an index permutation $a_t$ and a conjugator $g$ for each $t,i$ with
$$p_{a_t(i)}=\operatorname{conj}_g(z(t)p_i),\qquad \mathrm{factor}_t(i)=\omega(g).$$
Conjugacy invariance identifies its label with $t\cdot q(i)$. The chart pullback formula on tests then gives `OrbitalTranslation.Motion` with this label action, the original chart and the specified point translation. This construction retains the character factor even when the class label is unchanged.
