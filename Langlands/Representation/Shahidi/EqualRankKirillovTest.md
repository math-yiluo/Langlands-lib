# The normalized principal Kirillov test

The compact Kirillov model supplies the test vector used to evaluate a
Whittaker functional in Shahidi's equal-rank calculation. This module
implements the test in the reflected mirabolic model of
`EqualRankReflectedKirillov`.

Take the intersection of the standard mirabolic with the principal
congruence subgroup of level \(j\). The adjacent entries of its upper
unipotents lie in \(\mathfrak p^j\), so the reflected character is trivial
there whenever \(-j\) is at most the additive conductor. Compact induction
gives a section with prescribed value at the identity and support in the
unipotent saturation of that intersection. Projection to the mirabolic Levi
followed by reflection carries its support into `equalRankKirillovOrbit`,
the image of the smaller principal subgroup in the lower-right
upper-unipotent quotient. The inverse model equivalence realizes the
section by a vector of the original supercuspidal representation.

Set the prescribed value to the inverse real mass of the quotient orbit.
Against any vector fixed by the smaller principal subgroup, the product of
the two restricted Whittaker coefficients is the indicator of the orbit
times that value and the Whittaker functional of the fixed vector. The orbit
is open and compact, so positivity on opens and finiteness on compacts give
a positive finite mass. For a normalized Kirillov pairing its integral is
the Whittaker functional of the fixed vector.

Source: F. Shahidi, “Fourier transforms of intertwining operators and
Plancherel measures for GL(n),” *American Journal of Mathematics* 106
(1984), Proposition 1.2 and the compact test in the proof of Proposition 3.1.
