# A torus stabilizer gives finiteness on the integral Lie lattice

`Langlands.Ngo.ToralIntegralOrbitsStatement` is an internal consequence of the torus hypothesis on the stabilizer in the local comparison of Ngô §8.2. It supplies the regular toral point needed in `FiniteIntegralOrbitsStatement`.

For a `ReductiveLieOrbit` over a nonarchimedean local field $k$, the given stabilizer is identified with the group $J$ by an isomorphism onto the fibre of the action stabilizer at the base section. The homomorphism `centralizerMap` composes this isomorphism with the fibre inclusion and the canonical identification of the pullback along the identity with the original group $G$.

Suppose $J$ is a torus. For the tangent coordinate $x$ of the base section, `centralizerMap` represents the full Lie-element centralizer of $x$ on scheme tests. It embeds $J$ as a maximal torus of $G$, and $x$ is in the image of its differential. Over the chosen separable closure this gives a regular toral point, with all root differentials nonzero. For a smooth integral model the set of integral orbits in the stable class is therefore finite, using the finiteness of rational classes included in the orbit datum.
