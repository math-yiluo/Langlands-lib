# The pinning on the preimage of a Levi

The normalization comparison in Mœglin–Waldspurger I.6.3 (13), p. 164, motivates this construction for the proper Levi case. The geometric extension argument is derived here.

Use the square of `LeviPinningSquare`, with a map $j:T_G\to M$ whose composites with $M\to G$ and with the identification $T_M\simeq T_G$ give the chosen two torus inclusions. The pullback $G_{\rm sc}\times_G M$ contains the whole ambient covering torus via `torusInPreimage`. Its projection to $G_{\rm sc}$ is the usual inclusion, which proves injectivity on geometric points. Its projection to $M$ is the covering map to $T_G$ followed by $j$. Comparing the two projections proves that the map from $M_{\rm sc}$ agrees on its covering torus with the map of covering tori.

Take an automorphism $\theta$ of $T_G$, a map $v:T_G\to V$ to a commutative group scheme, and a homomorphism $\rho$ on geometric points of $M$. Suppose a pinning on the smaller complex for $(1-\theta)$ followed by $v$ uses the given covering torus inclusion and the map to $M$ followed by $\rho$. Require the adjoint coordinates after $v$ to agree with $\rho$ after $j$, and the twisted action at the origin on these coordinates to be induced by $\theta$.

`extension` constructs a `PinnedTorus.CoverExtension` with projection through $M$. The Galois actions commute with the scheme maps. The differential identity follows by evaluating the difference of torus morphisms as the quotient of their point values, using commutativity on the torus and the two adjoint coordinate identities. The construction thus keeps the degree-one coordinates even for points of the larger torus outside the image of the smaller one.
