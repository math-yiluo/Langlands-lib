# Pinned geometric torus representative

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.2, pp. 28–29 and I.6.3, p. 160, use a pinning carried to a rational
pinning by $g$. In the absolute formula,
$$
 u_\sigma=g^{-1}\sigma(g),\qquad k_\sigma=r_T(\sigma)n_E(\omega_T(\sigma)),
 \qquad V_T(\sigma)=k_\sigma u_\sigma.
$$
`PinnedTorus` records point maps for the simply connected and adjoint tori,
a [twisted space](../TwistedSpace.md) for the adjoint group, and the input
identities for this calculation. The maps and groups are parameters.
`r` and `n` supply the coroot products and Springer representatives in these
coordinates. The splitting identity for their product, its invariance under
the twist in the adjoint group, membership of $k_\sigma u_\sigma$ in the
torus and cochain regularity are hypotheses. The construction of the
pinning and verification of those hypotheses from root data are separate.

`representative` is $(V_T,\nu_{\rm ad})$. To prove `cycle`, first multiply
the splitting identity for $k$ under the action
$\operatorname{Int}(u_\sigma)\circ\sigma$ by $u_{\sigma\tau}$. The
coboundary identity for $u$ gives the cocycle identity for $V_T$. In the
adjoint group write $e$ for the twisted origin, $\theta=\operatorname{ad}(e)$
and suppress the map from the simply connected group. The origin satisfies
$\sigma(e)=u_\sigma^{-1}e u_\sigma$. Rationality of $\nu e$ gives
$$
 \sigma(\nu) u_\sigma^{-1}\theta(u_\sigma)=\nu.
$$
Hence $\nu^{-1}\sigma(\nu)=\theta(u_\sigma)^{-1}u_\sigma
=\theta(V_T(\sigma))^{-1}V_T(\sigma)$, the required differential.

`Transport` uses common torus coordinates after left conjugation by $h$.
It transports the embeddings of the simply connected torus and the Springer
representatives by conjugation and replaces $g$ by $g h^{-1}$. The coroot
and adjoint torus coordinates stay fixed. Multiplication in the ambient
group gives $V'_T(\sigma)\,j(z_\sigma)=V_T(\sigma)$ in these coordinates
when the image of $j(z_\sigma)$ is $h^{-1}\sigma(h)$.
`Transport.inverse_pair` applies the [restriction of the pairing](TorusPairingCharacter.md)
to deduce the variation of the inverse pairing with a fixed dual cycle.
