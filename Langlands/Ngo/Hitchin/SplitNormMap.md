# The norm over a framed lift

Let $Y$ be the family of curves of a parameter $a$, let $Z\to Y$ carry a
finite group action, and fix $V\to Y$ with both a lift to $Z$ and a regular
torus frame. Suppose $J$ represents restriction of units from $Z$, and $K$
has coordinates in $J$ indexed by a basis of the cocharacter lattice.
`UnitRestriction.splitNormMap` is a group scheme homomorphism over $V$ from
$K_V$ to the specialization of $H$ over $V$. This construction uses a chart
of $H$ in every regular frame. It does not assert descent to $Y$ or
extension across the discriminant.

In `normAt`, the inverse of the chart turns the product `deckNorm` into a
point of the specialized group. To prove `normAt_natural`, evaluate the two
points in the restricted chart at each character. The product restricts by
`deckNorm_restrict`, and the evaluation of the translated point restricts by
naturality of the chart. For a test scheme over $V$, `normPoints` transports
this homomorphism along the two base change equivalences. Functoriality of
restriction of frames then gives a natural family, so `homOfPoints` produces
the required morphism. `splitNormMap_points` computes it on every test.

This is the framed part of the induced torus norm used for the component
calculation in Ngô, *Fibration de Hitchin et endoscopie*, Lemma 6.6,
pp. 30–32. It expresses the product in regular centralizer coordinates
for the application to *Le lemme fondamental pour les algèbres de Lie*,
Proposition 4.10.3, pp. 72–73.
