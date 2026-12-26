# Adelic generation in the character comparison

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.7.4, printed pp. 876–878, use (2) and (3) to pass from equality of characters on specified subgroups to equality on $I_\star(\mathbb A_F)$. `DescentGenerationStatement` gives the underlying generation and openness assertions in restricted product coordinates.

Use $I_i=I_\star(F_i)$ and write $G_i=\bar G_\star(F_i)$ as a subgroup. Outside $V$ put $K_i=\operatorname{ad}_{h_{\star,i}}(K_i^{\rm amb})\cap I_i$, so $G_i\cap K_i=K_{\star,i}$. The restricted product `Adeles K` allows exceptions at finitely many places, and its levels at the finite set $V$ may be arbitrary. `slice` is the subgroup supported on the given set, `localSubgroups` imposes pointwise membership, and `integral` imposes the levels outside the given set and identity on it.

For $D$ the image of the rational points of $\bar G_\star$, `approximants` is the product in (2),

$$
D\,\bar G_\star(F_{V'})\prod_{i\notin V'}K_{\star,i}.
$$

The closure hypothesis asks that this product approximate every adelic point of the connected group in the ambient topology. This is the consequence of (2) under continuous inclusion. The other local hypothesis is (3), $I_i=G_iK_i$ for $i\notin V$, with the levels open there.

Suppose $M$ contains $D$ and the full integral product off $V$, $B$ contains the subgroup supported on $V$, and $Y$ contains the connected subgroup supported on $V'\setminus V$. The conclusion is that $M\vee B$ is open and $M\vee B\vee Y=I_\star(\mathbb A_F)$, where joins denote generated subgroups. This supplies the topological conditions in the auxiliary argument when $B$ is the group at $V$ and $Y$ is the image of the auxiliary group. The character comparison uses triviality on the integral subgroup as on pp. 877–878. The statement does not establish the local arithmetic assertions (3) or (4), the choice of $V'$ in (2), or that triviality. There are no measure factors in this group calculation.
