# Normalized Hilbert induction from the covered adelic Levi

Let $P$ be the covered standard adelic parabolic, let $m$ denote `adelicParabolicLeviProjection`, and let $\rho$ act by linear isometries on a complex inner product space. `normalizedInducing` gives the action by bounded operators

$$\sigma(p)z=\sqrt{\Delta_P(p)}\,\rho(m(p))z,$$

where $\Delta_P$ is Mathlib's modular character. The scalar is the positive square root, viewed in $\mathbb C$. Its multiplicativity gives the representation law. The orbits are continuous if the Levi action has continuous orbits, by continuity of the projection and the modular character. The squared norm scales by $\Delta_P(p)$, so `parabolicHilbertCoinduction` yields the Hilbert realization `normalizedHilbertInduction`. A Levi element central in the ambient group that acts by a scalar on the inducing space acts by that scalar in this realization. Indeed the modular character there is one, and `HilbertCoinduction.central_scalar` passes the scalar action from sections to the completion.

`matchesLocalInduction_normalized` takes a Levi section family and a linear identification that intertwines the Levi actions at the places outside the chosen finite set. It proves `MatchesLocalInduction` for the same identification. The witness at a place is `twistedParabolicEmbedding`. The local projection formula identifies the Levi factor, and `sqrt_modularCharacter_twistedParabolicEmbedding` identifies the normalizing scalar. These are the two factors in the local inducing representation with trivial radical character.
