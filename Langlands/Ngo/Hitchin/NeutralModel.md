# Smooth homomorphisms onto the relative identity component

The norm calculation in Ngô, *Fibration de Hitchin et endoscopie*,
Lemma 6.6 (pp. 30–32), uses the connected model of a torus. This module
gives a general method to restrict a smooth homomorphism to such a target
in the calculation of Picard components of *Le lemme fondamental pour les
algèbres de Lie*, Proposition 4.10.3 (pp. 72–73).

For a commutative group scheme $J/S$, `NeutralModel J` consists of a smooth
commutative group scheme with geometrically connected fibres and a
homomorphism representing the relative identity component in $J$.
`ofSmooth` chooses one for smooth $J$ by `RelativeIdentityComponent.smoothExistence`.
The open immersion lets the subgroup inherit commutativity.

For a homomorphism $q:K\to J$ with geometrically connected source fibres,
`factor` maps $K$ to this model. Indeed $K$ represents its own neutral
component, and a homomorphism preserves neutral components. If $q$ is
smooth then `factor_smooth` gives smoothness by base change along the open
immersion.

Assume also that $K$ is smooth and $J$ is affine over $S$. The neutral
model is affine on each residue fibre, since after base change to that
field its open inclusion is also a closed immersion. Thus
`GroupScheme.Lie.surjective_of_smooth_of_connected` applies over each
residue field. Every target point lies under a point of the fibre over
its image in $S$, giving `factor_surjective`. In `factor_quotient`,
smoothness supplies flatness and local finite presentation. Composing
with the monomorphic inclusion preserves the kernel subfunctor, so the
factor is an fppf quotient by the full kernel of $q$.
