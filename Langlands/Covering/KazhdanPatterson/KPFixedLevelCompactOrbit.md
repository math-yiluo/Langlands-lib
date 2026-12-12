# Compact right orbits of fixed-level Eisenstein sections

`KPFixedLevelCompactOrbitStatement` places the right translates of a smooth
Kazhdan–Patterson inducing section by a compact subgroup in a single fixed-level
section space. At positive rank the space uses the standard matrix representation
and the growth exponent `kpSectionGrowthExponent` of the inducing character.
The map sending a compact subgroup element to the corresponding section is continuous.

The proof shrinks a finite level so all its conjugates by the compact subgroup lie
in the original level. This gives right invariance of every translate under the
shrunk level. To prove continuity, the right-translation covariance of the
enveloping derivatives expresses the derivative of a translate as a finite sum of
fixed derivatives evaluated at translated points, with smooth coefficients in the
archimedean component of the translating element. Joint continuity gives local
uniform estimates on compact sets of evaluation points. The compact-control theorem
for fixed-level sections then gives continuity in the section space.
