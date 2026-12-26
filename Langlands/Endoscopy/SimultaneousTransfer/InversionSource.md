# Orbital tests on the rational points of the inversion twist

This constructs [Source](Source.md) for $G=\mathbb G_m$ twisted by
inversion and identifies its two orbital integral conventions with
[the scalar ones](InversionMeasures.md). The normalization follows
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.3 p. 5 and I.2.4 pp. 34–35
(`moeglin-waldspurger-2016-twisted-stabilization-1`). The comparison is
derived here.

First let $H$ be a subgroup proved equal to the trivial subgroup of a
second countable locally compact Hausdorff group with a two-sided Borel
Haar measure. `OrbitMeasure.ofTrivial` transports the mass-one convention
along this equality. For any finite overgroup, `ofTrivialComponents`
transports the corresponding comparison with counting measure. For the
trivial character, `ofTrivial_orbital` identifies integrability and the
integral on the quotient with integrability and the integral on the group.
Both follow from the measurable equivalence for the trivial quotient.

Let $F$ be a nonarchimedean local field in universe zero of characteristic
zero, with any Borel Haar measure $dg$ on $F^\times$. `rationalSource dg`
uses the [regular model](InversionRegular.md) at every point, the
[transported Haar measure](InversionDensity.md), and $\omega=1$.
On the neutral centralizer it uses the construction above, since
`neutral_eq_bot` identifies its image with the trivial subgroup. On the
full centralizer it uses counting measure and the associated quotient
measure. The component index is two by `rational_centralizer_card`.
Conjugation acts trivially on the common neutral subgroup, so the identity
isomorphism preserves the measures (`coherent`).

`converges` and `normalized_eq` use the trivial quotient comparison to
apply `rational_integrable` and `rational_integral`. In particular, with
$s$ the scalar coordinate, the normalized form at $p$ is
$\operatorname{orbital}(dg,s(p))(f\circ s^{-1})$.
Finally `fullIntegral_eq` applies `Source.inv_index_mul_normalized` with
`centralizerIndex` and the scalar `full_eq`. Both full integrals are half
the common neutral integral.
