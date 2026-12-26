# First vanishing lemma for the auxiliary average

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.7.1 (3), printed p. 872, and VII.7.4, pp. 876–878, consider

$$
\bar\varphi[V',d_V]=\sum_c |U_c|^{-1}\sum_{t\in U_c}\omega(s_c(t)h[c])\bar f[c,s_c(t)].
$$

The outer index ranges over the chosen rational classes. Work after the character transport in VII.7.4 (1), on the restricted product of $I_{\star,i}$ with levels $K_i=\operatorname{ad}_{h_{\star,i}}(K_i^{\rm amb})\cap I_{\star,i}$ outside $V$. Write $G_i$ for the connected subgroups. `FirstVanishing.auxiliary` is their product supported on $V'\setminus V$. For each class, `Term` gives a section $s_c$ of the quotient by the center and the image of the simply connected group. The characters agree on these two subgroups. At $V$ the local action permutes the matching classes, the factor transforms by $\omega_H^{-1}$ and the orbital term by $\omega$. At the auxiliary places the given local laws concern transport of the compact subgroup and covariance at a fixed matching pair. `complete` states independence of the full factor obtained by multiplying the matching row by the outside factors. These are hypotheses on the realized data.

`Term.weighted` uses the representative character times `Y.weight`, which represents $\omega(h[c])$. The maps are transfers on the orbital quotients of `Endoscopy.SimultaneousTransfer`. With $z_c=\omega(h[c])\bar f[c,1]$ represented by `Y.value`, `DescentFirstVanishingStatement` gives

$$
|U_c|^{-1}\sum_{t\in U_c}\omega(s_c(t)h[c])\bar f[c,s_c(t)]
=\begin{cases}z_c&\omega=\omega_H,\\0&\omega\ne\omega_H.\end{cases}
$$

The second conclusion sums this identity. In particular the inequality of the characters implies the vanishing lemma, also for an empty set of rational classes. The equality case is the evaluation of the character sum on p. 877. Only the inner sum is averaged.

Four named calculations are explicit premises. `DescentGenerationStatement` uses the connected density (2) and local decomposition (3). `DescentUnramifiedStatement` uses the unramified coset and level hypotheses for (4) and continuity. `DescentLevelsStatement` converts transport of compact subgroups to the inverse character scalar at $V$. `DescentAuxiliaryStatement` gives the action at $V$ and the character on the auxiliary quotient. The present statement assumes the indicated arithmetic and local data, including the identification of the transported characters and their agreement on the diagonal subgroup $D$. It does not construct the centralizers, the local transfers or the representatives in the geometric problem.
