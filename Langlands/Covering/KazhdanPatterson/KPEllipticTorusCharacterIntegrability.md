# Integrability of elliptic torus character products from local bounds

The condition `LocallyBoundedEllipticCharacter p Θ` asks that
`|D(p(t))|^(1/2) ‖Θ(t)‖` be bounded on the regular elliptic points in a neighborhood
of each element of the covering group. The formulation restricts the local bound
in Li's character theorem to the elliptic locus.
[Li, *La formule des traces pour les revêtements de groupes réductifs connexes. II*, Théorème 4.3.2 and Corollaire 4.3.3](https://www.numdam.org/item/ASENS_2012_4_45_5_787_0/)

`integrable_ellipticTorusCharacterProduct_of_compact_representatives` proves
integrability for the quotient function defined by `ellipticTorusCharacterProduct`
with respect to any finite Borel measure, given a compact set of representatives
and local bounds for both characters. A finite subcover of the compact set gives
uniform bounds `Bρ` and `Bπ` there. At a regular elliptic point the norm of the
product is the product of the two discriminant-weighted norms divided by
`Nat.card T.RationalWeylGroup`, hence is bounded by the corresponding product of
the uniform bounds divided by the same denominator. The function vanishes at the
other points. Every coset has a representative in the compact set, so this is a
global bound for the measurable quotient function.

`integrable_ellipticTorusCharacterProduct_of_local_bounds` applies the result to
an elliptic torus in a cocycle cover by roots of unity with local splitting data.
`KPEllipticTorusCompactWindow` provides the compact representatives and proves
compactness of the quotient, so any Haar measure on it is finite.
