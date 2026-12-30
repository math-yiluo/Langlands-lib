# One projected orbital formula for two unit calculations

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, pp. 185–187 and II.1.5, pp. 194–196, use ordinary
weighted integrals at general translates in the construction of singular
values. The descent in II.4.1 (1), pp. 300–301, also uses the ordinary
weighted integral. This module identifies the upper integral of
[parabolic face descent](ParabolicFaces.md) with a term of the
[moving height calculation](UnitHeightOrbit.md) when both are given by
one orbital formula.

Fix a `HeightOrbit` on the interval from $L$ to $H$, an intermediate
index $R$ and a shift $a$. `intermediate` realizes the flat of $R$ in
the Levi arrangement of the orbit. `quotientWeight` descends its projected
weight to $Z\backslash G$ using invariance under $Z$. The same group,
twisted space, compact open, origin and Haar measure of mass one on the
compact open define `ambientForm` for a given family of test maps.
`unitOrbit` takes the shifted point, the fixed subgroup $Z$ of its
centralizer, the given orbital measure, the unramified character and
the discriminant factor for the shifted automorphism.

`ProjectedRow` requires an identification of the intermediate ordinary
form with this ambient form and a formula for the distribution on every
Schwartz–Bruhat test in `UnitOrbit.Represents`. For `density_eq`, evaluate
on a quotient representative. Triviality of the character on $Z$ selects
the orbital formula in `weightedOrbit`, and commutativity of complex
multiplication gives the twisted integrand. `ProjectedRow.ordinaryAt`
then specializes the test formula to the unit by `orbitUnit`. Substitution
of the density gives the desired ordinary integral in the given Haar
coordinates.

For a lower index $B'$, `ProjectedRow.Faces` requires a `FaceHeights`
family with this full quotient weight. One sufficient condition, proved
in `full_eq`, is equality of the root sets and projection of the upper
heights from the original heights on one representative of each coset.
Compare the two projections with `projectedInvariance`, taking zero as
the common translation. The definition also requires integrability of
each contributing face density, its `IsFace` chart and a test formula
for the lower distribution. Only indices with nonzero relative
determinant contribute. `ProjectedRow.pair` substitutes the common
weight in the upper test formula and uses these data to obtain
membership in `orbitRows`. The construction assumes the indicated test
and face formulas and does not assert existence of the charts.
