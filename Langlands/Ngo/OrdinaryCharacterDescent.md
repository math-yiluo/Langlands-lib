# Integral character descent for an ordinary pair

`Langlands.Ngo.OrdinaryCharacterDescentStatement` formulates the character
calculation behind the use of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Proposition 8.2.7, pp. 147–149, in the ordinary comparison of
Theorem 1.11.1. The geometric input `Local.GeometricArcCentreStatement`
is explicit. It concerns the components of a split regular centralizer
along an arc, as in §3.9.

Fix an ordinary pair and express its endoscopic point as a fixed dual point
$\xi$ in the separable closure used for the unramified field. Let $N$ be
the full ambient section model and $M$ its relative identity component,
both with their specified generic identifications. The first conclusion is
`IntegralKottwitzTest` for $N$ and $\xi$. It concerns algebraic unramified
integral points and every cocharacter representing their Kottwitz class.

For the second conclusion use the completed unramified field and a
coefficient automorphism preserving its integers in both directions.
Suppose a coset fibre for $M$ has the Kottwitz coordinates of
`KottwitzCosetMass`. The smoothness and geometric connectedness witnesses
in this assertion are available from `IsNeutralModel`. The loop character
uses **$\xi^{-1}$** on the neutral coordinates. It is trivial on all
completed integral points of $N$ and factors uniquely through the twist
coinvariants of the full Picard group. Agreement is required on every
loop representative. There is no assertion of equality of the two local
counts here.
