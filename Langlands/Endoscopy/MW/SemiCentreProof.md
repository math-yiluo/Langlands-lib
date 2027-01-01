# Transport on origins and their central classes

`semiCentre` proves `SemiCentreStatement`, a semilinear form of the pinning comparison used by Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.2, p. 4 and I.1.11, p. 16.

The two action identities imply that the adjoint action at $F(x)$ intertwines with that at $x$ under $f$. For a pinned origin $x$, precompose the semilinear pinned map with the pinned automorphism at $x$. Rewriting by the intertwining equation and applying `SemiPin.cancel` shows that the automorphism at $F(x)$ is pinned. This defines the map `send` on the fibres.

Left equivariance gives injectivity by cancellation of $F(1)$. For surjectivity, fix one source origin and divide an arbitrary target origin by its image. This ratio belongs to the ordinary centre. Lift it by the isomorphism on centres induced by $f$ and translate the source origin by the lift. The two action identities also intertwine twisted conjugation, so the equivalence preserves and reflects the relation of central conjugacy. `Quot.congr` gives the required equivalence, unique by induction on representatives.

A further inner correction preserving the semilinear pinning is itself pinned by cancellation. Rigidity and triviality of the pinned projection on inner automorphisms make its conjugator central. Translation by its image under $1-\beta$ gives the corrected origin, representing the same central class.
