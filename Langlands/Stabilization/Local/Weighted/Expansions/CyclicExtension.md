# Extending a twisted action to the ambient group

`CyclicExtensionStatement` formalizes the forward representation construction of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.4, pp. 327–328, before formula (1). The groups in the application are the rational points of the inner untwisting extension. We use its chart `TwistExtension`, with base point $t=\gamma_0$, inclusion $i$ and $d=q(t)$. The groups $G,H$ are locally compact Hausdorff and sigma compact. `Untwists` includes generation of $D$ by $d$ and $q(Z(H))$. The hypothesis on `period` says that $d$ has finite order $N$ modulo this central image.

An admissible irreducible complex representation $\pi$ of $G$ and the unit $U=\widetilde\pi(\gamma_0)$ describe the twisted representation. Its value at $g\gamma_0$ is $\pi(g)U$. The intertwining identity for $U$ is exactly the right covariance condition in this chart. The given locally constant character $\chi$ of $Z(H)$ agrees with $\pi$ on the intersection with $i(G)$. Here `scalarUnit` maps a nonzero scalar to the corresponding invertible linear endomorphism.

The assertion gives an admissible irreducible representation $\rho$ on the same space and a single $c\in\mathbb C^\times$ such that
$$
\rho(z i(g)t^n)=\chi(z)\pi(g)(c^{-1}U)^n \qquad(n\in\mathbb Z).
$$
In particular $\rho\circ i=\pi$, and its restriction to the twisting fibre is $c^{-1}\widetilde\pi$. Whenever $t^N=z i(g)$ we have $U^N=c^N\chi(z)\pi(g)$. Thus $c$ is an $N$-th root of the Schur scalar of the source, and the formula retains its effect on the fibre. Existence of the chosen central character extension and the character distribution identities are separate questions.
