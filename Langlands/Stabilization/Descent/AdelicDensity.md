# Adelic abelianization modulo the global image

`AdelicDensityStatement` gives the topological argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.6.3, pp. 836–837, in restricted product coordinates.

For each finite place $i$ take a continuous open surjective homomorphism
$\varphi_i:G_i\to H_i$ to a commutative topological group. Use subgroups
$K_i,L_i$ to form the restricted products. For almost all $i$ assume that
$K_i$ is open and $\varphi_i(K_i)=L_i$. Write $G_f,H_f$ for the two
restricted products. `finitePlaceMap` is the homomorphism
$\varphi_f:G_f\to H_f$ acting coordinate by coordinate.

For the archimedean factors take a continuous open homomorphism
$a:G_\infty\to H_\infty$, again with commutative target. Let
$\Delta\le H_\infty\times H_f$ have dense projection on $H_\infty$.
Then both $\varphi_f$ and the composite
\[
 G_\infty\times G_f\xrightarrow{a\times\varphi_f} H_\infty\times H_f
 \longrightarrow (H_\infty\times H_f)/\Delta
\]
are continuous, open and surjective (`IsOpenQuotientMap`). Surjectivity of
$a$ is unnecessary.

In VII.6.3 the finite factors are $G(F_v)$ and $H^0_{\rm ab}(F_v;G)$.
The equality on levels is VII.6.2 (1), p. 835, with $L_v=H^0_{\rm ab}
(\mathfrak o_v;G)$. The archimedean factors are the products of the analogous
local groups over the infinite places. The subgroup $\Delta$ is the image of
$H^0_{\rm ab}(F;G)$ in $H^0_{\rm ab}(\mathbb A_F;G)$. Its projection density
is the input cited from [48], Lemma C.5.A, on p. 836. The statement assumes
this density, the local properties and the restricted product coordinates.
It needs neither discreteness of $\Delta$ nor a construction of abelianized
cohomology.
