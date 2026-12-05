# Truncated singleton contour shift on crossing planes

`setIntegral_singletonPlaneShift` rewrites the crossed residues in
`setIntegral_singletonBallShift` as Euclidean integrals on imaginary crossing
planes. Each crossing in the open strip joins the singleton to an interval of
the same block rank. The vertical wall integrals are over closed balls, and
the two horizontal edge integrals retain their truncation-dependent heights.

For a crossing indexed by `h`, `singletonPlaneResidueCoefficient` uses inverse
unit-line coordinates to recover the transverse point from a point on the
plane. It evaluates the numerator and all the remaining first-block factors on
that transverse slice at its pole. The graph point belongs to the open ball on
the crossing plane exactly when the transverse vector is in the closed ball
and the pole lies strictly between the two edge heights.

Each plane coefficient is assumed strongly measurable and integrable on its
open ball. The scaled measure-preserving projection pulls integrability back
to the corresponding slice region. The proof writes the filtered residue sum
using indicators, exchanges the finite sum and integral, then applies
`setIntegral_singletonCrossingProjection` to each term. The reciprocal positive
slope is absorbed by the change of measure, leaving the density
`√(m t * m h / (m t + m h))` on the plane. The overall factor is `2πi`.

The formula is a finite-radius step in the contour method of C. Mœglin and
J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Annales scientifiques de
l'École Normale Supérieure 22 (1989), §II.2, pp. 646–647. It combines the
one-line shift with the centre-difference measure calculation for equal block
ranks.
