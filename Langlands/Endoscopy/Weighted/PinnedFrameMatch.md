# Jordan products on a frame torus

The quotient and the fixed torus in the isogenies of Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §5.3, p. 151 intervene
in the passage from a group argument to the regular Lie argument at
the start of §5.4 on p. 152. This module derives two character tests
for that passage in the coordinates of a specified frame.

Work over a nonarchimedean local field of characteristic zero. Take a
Jordan decomposition `I` of the geometric argument and a `PinTorus` of
the frame inside the pinned connected centralizer of the torsion part.

* Given a frame logarithm, `product` multiplies the geometric torsion
  coordinate by the rational exponential on the same torus. Its image
  is the original argument by the image formulas and commutation of
  the Jordan factors. The torsion coordinate has finite order prime to
  the residue characteristic by injectivity of the torus inclusion.
  `rational_iff` uses the same injectivity and Galois descent to identify
  existence of a rational preimage with ordinary Galois invariance of
  the torsion part in the endoscopic group.
* `evaluate` pulls the characters of the pinned centralizer back to the
  geometric frame torus. Character multiplication gives `evaluate_mul`.
  Functoriality of point evaluation identifies the evaluation of the
  torsion coordinate with the pinned values.

`OrbitMatch` takes the original pinning of a twisted Levi model and Lie
diagram data with this first centralizer. It specifies orbit coordinates
agreeing on the quotient with the reference transport, a lift of the
transported torsion point to the original torus, and a compatible
connected fixed embedding at that lift. In `transport`, pulling back
along the frame isomorphism cancels the inverse in the reference map.

With a lift of the pinned action and `DiagramTwistedSupportStatement`,
`roots` applies the fixed embedding's signed weight formula to the
torsion value. Given also `AmbientRegular` at the argument and the
frame logarithm, `regular` proves avoidance of all signed root
hyperplanes for the product. Conjugation by the inverse of the
endoscopic frame element exhibits the required representative for
`OrbitCoordinates.regular`. The fixed torus and its cocharacter map
come from the embedding at the torsion point.

For a root chart in these same character coordinates `evaluate_rational`
agrees with chart evaluation on rational points by scalar extension.
`rational_tests` thus supplies both tests for the rational chart when a
rational point mapping to the given torsion coordinate is provided.
The two geometric tests only require the lift to the original torus
over the separable closure.
