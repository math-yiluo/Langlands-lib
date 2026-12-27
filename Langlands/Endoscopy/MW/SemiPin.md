# Semilinear pinned maps on geometric points

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.2, p. 4 and I.1.11, p. 16, use Galois transport of pinnings and the twisted centres they determine. `SemiPinStatement` isolates the composition and cancellation needed to compare such transport with linear maps. It is a derived statement about split pinnings over an algebraically closed field.

For a field automorphism $\sigma$, `SemiPin p q σ f` requires a pinned group-scheme isomorphism from the scalar pullback of $p$ to $q$. Its map on points after pulling back the input section along $\operatorname{Spec}(\sigma)$ must equal the supplied group isomorphism $f$. This uses the whole pinning, including the chosen simple root homomorphisms.

The composite with a second map of scalar type $\tau$ has scalar type $\tau\circ\sigma$. Precomposing by a linear pinned isomorphism also preserves the condition. For a group-scheme isomorphism $E$ out of the target group $H$, the map $E\circ f$ is semilinear pinned for $\sigma$ exactly when $E$ is pinned. Local finite type of $H$ is explicit for detection of equality on geometric points.
