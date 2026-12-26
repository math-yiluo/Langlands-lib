# The adjoint image of the auxiliary level

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.7.4 (4), printed pp. 877–878, consider, for $v\notin V$, the image of

$$
K_v^I=\operatorname{ad}_{h_{\star,v}}(K_v)\cap I_\star(F_v)
\quad\text{in}\quad \bar G_{\star,\mathrm{AD}}(F_v).
$$

Its containment in $K_{\star,\mathrm{ad},v}$ makes the pulled-back unramified character $\omega_H$ trivial on $K_v^I$. The character $\omega$ is already trivial there because $V$ contains the ramified places.

`AdjointLevel` records a square of homomorphisms. The horizontal maps $p:I\to A$ and $q:U\to B$ are the adjoint maps on rational points and on points over the unramified extension, respectively. The vertical maps $j:I\to U$, $r:A\to B$ compare the fields. `level` is the unramified analogue of $K_v^I$, `connected` represents $\bar G_\star$ there, and `adj`, `adjNr` are the two adjoint levels. The coset hypothesis is the consequence of surjectivity from $Z(G)^\theta_{p'}$ recalled on p. 877. Each element of `level` is a product of an element of `level` intersected with `connected` and a representative in `Z` killed by $q$. The connected level maps into `adjNr`, whose preimage under $r$ equals `adj`.

`DescentUnramifiedStatement` concludes (4), the local triviality of $\omega_H$, and

$$
\prod_{v\notin V} K_v^I\ \subseteq\ \ker \omega\cap\ker\omega_H
$$

inside the restricted product, filling the components at $V$ with identities. The characters have values in $\mathbf C^\times$ with multiplicative normalization. Their continuity is explicit, as are the local unramified conditions for $\omega$ and the adjoint character, and the description of the restriction of $\omega_H$ at each place. The theorem leaves the arithmetic coset and level inputs as hypotheses. No convergence convention for an infinite character product is assumed.
