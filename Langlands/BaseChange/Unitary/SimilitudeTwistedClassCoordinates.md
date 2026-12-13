# Twisted classes in norm coordinates

This module gives the coordinate and localization part of the twisted fibre calculation in Clozel, *The fundamental lemma for stable base change*, Duke Math. J. **61** (1990), pp. 285–286, (6.6)–(6.11).

`exists_twistedGramReference` starts with an adelic point in the fibre. Its Gram witness gives an ambient norm solution for the diagonal point. The centralizer field stays a field after extension because it embeds into the extended division algebra. Thus `cyclicNormResolution` provides descent on both coefficient algebras and a rational reference consisting of an ambient norm solution with a compatible parameter.

`exists_twistedClassNormCoordinates` uses this reference over the ground field and its image over the adeles. The two Gram coordinate relations are total on the relevant points by the rational and adelic witness constructions. Two coordinates agree precisely when the points are twisted conjugate, by cyclic descent and the comparison of conjugators with norm-one and principal conjugators. Consequently the relations give injections on class sets.

Extending coefficients sends a rational coordinate to the corresponding principal idèle class. In the other direction, `GramReference.realize_rational` realizes any rational coordinate whose image already occurs adelically. Its image is twisted conjugate to the given adelic point, so invariance of the local norm conditions places it in the required fibre. These properties give `SimilitudeClassNormCoordinates`, retaining the adelic Gram relation for computing the obstruction.
