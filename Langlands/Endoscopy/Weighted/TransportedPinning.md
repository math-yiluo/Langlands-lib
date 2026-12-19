# Moving the pinning along a stable orbit

This construction transports the geometric data of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.2 and I.6.3,
as encoded by `PinnedTorus`. It gives the transport used in the absolute
factor calculation from a single pinning and a geometric transporter.

Let $g$ be a simply connected point with $g^{-1}\sigma(g)$ represented
by $z_\sigma$ in the simply connected torus. Assume that $z$ is regular
in the sense used for cochains and that $d(z_\sigma)=1$ for each
$\sigma$. `Conjugation` requires that the covering map take the simply
connected torus into the adjoint torus, that conjugation through this map
respect the Galois action and that division of the original cochain by a
regular cochain preserve regularity.

`conjugate` acts on the torus embeddings and the Springer representatives
by left conjugation by $g$ or its image $\pi(g)$. It acts on the twisted
origin by `B.conj` with argument $\pi(g)^{-1}$ since `B.conj` uses right
conjugation. The element taking the pinning to a rational one becomes
$g_T g^{-1}$. Substitution in the splitting identity cancels the extra
Galois factors. Substitution in the formula for $r n u$ changes its torus
coordinate from $v$ to $v z^{-1}$.

The torus embeddings are compatible with Galois transport because the
difference between $\sigma(g)$ and $g$ acts trivially by conjugation
on the respective tori. The twisted differential identity and
$d(z_\sigma)=1$ show that $\pi(g^{-1}\sigma(g))$ centralizes the origin.
It therefore also centralizes the point defined by the torus coordinate
$\nu$. This proves rationality after conjugation. `transport_conjugate`
gives all five transport identities, while `point_conjugate` identifies
the resulting point with the conjugate of the original one.
