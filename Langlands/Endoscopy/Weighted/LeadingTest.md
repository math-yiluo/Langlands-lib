# Affine pullback on the grade of a leading centralizer

Waldspurger, *Endoscopie et changement de caractéristique – intégrales orbitales pondérées*, §6.9, p. 1806, uses invariance to replace the test just before (13). The affine map on grades appears in *Endoscopie et changement de caractéristique* (preprint), §5.3, p. 52, in the construction preceding (4). The invariant case uses the test itself in place of its average. The volume and discriminant factors are separate from this calculation.

For two charts, write $G$ for the ambient group and $H$ for the smaller one. `GradeEmbedding` requires that $\operatorname{Ad}(n^{-1})\circ dj$ pull the ambient depth-$d$ lattice at $v$ back exactly to the smaller one at $w$, and induce the given additive map $\tau$ on their reductions. Here $j:H\to G$ is a group morphism and $n\in G(F)$. Given $Z$ in the smaller grade and a test $\varphi$ on the ambient grade, `leadingTest` is the common function

$$a\longmapsto\varphi(\tau(Z+a)).$$

`LeadingTestStatement` takes a lift $z$ of $Z$ fixed by $H(F)$ and assumes $\varphi$ invariant under the ambient residual group. For any $b_0$ in the Lie algebra of $H$, $h\in H(F)$ and $k_0$ in the compact subgroup realizing the ambient action, set

$$ X=\operatorname{Ad}((j(h)n k_0)^{-1})dj(z+b_0),\qquad Y=\operatorname{Ad}(h^{-1})b_0. $$

Then $X$ lies in the ambient lattice exactly when $Y$ lies in the smaller lattice. Inflating $\varphi$ at $X$ gives the same value as inflating `leadingTest` at $Y$, with both inflations extended by zero. Indeed $X$ is the conjugate by $k_0^{-1}$ of the transported $z+Y$. The compact action preserves membership, and on the grade its effect disappears by invariance. Additivity of reduction then supplies the translation by $Z$.
