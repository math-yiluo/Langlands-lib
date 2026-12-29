# Rational representatives in each twisted connected centralizer

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 152, uses representatives up to conjugacy by the rational points of the connected centralizer of the translated torsion point. This module realizes the existing Lie indices of an arbitrary frame family in those coordinates.

`Parameter.orbitAt_iff` shows that any rational member of the orbit gives precisely the same stable class. Composing a geometric transporter with the inverse of another gives conjugacy to that member.

`Family.rational_iff` identifies the group acting in the count with the image of the rational points of the rebased group. A geometric preimage of a rational element is fixed by every coefficient automorphism because the closed embedding is monic. The descent of that preimage proves surjectivity. Naturality of extension of scalars gives the reverse inclusion.

`representative` chooses the preimage of a given Lie index under the differential bijection of `DiagramFrameOrbit`. `representative_mem` and `representative_image` record the two properties of this preimage. `representatives` transports coverage and separation through the rational group identification and the equivariance and injectivity of the differential. These statements hold for each twist including those with no rational member in the geometric orbit.
