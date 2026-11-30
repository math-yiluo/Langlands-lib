# Germs along lifts to pro-étale neighbourhoods

The germ of a section along a lift is obtained by taking its germ along the
diagonal of the neighbourhood and then restricting to the lift. The identities
in this module follow from this formula and composition of restrictions. For a
lift through the closed point of a strictly henselian local neighbourhood,
`strictlyHenselianGermIso` packages the bijectivity of the germ as an isomorphism.
Naturality for a square of lifts follows by applying the two composition
identities on either side. For an isomorphism of geometric points over the base,
`resOver_inv_eq_transport` computes the inverse reparametrization by restriction
along the inverse isomorphism. This follows from the global-sections comparison
for an isomorphism and the fact that the two restrictions compose to the identity.
These comparisons apply to the strictly henselian neighbourhoods in the stalk
description in Laumon (1987), (2.2.1).
