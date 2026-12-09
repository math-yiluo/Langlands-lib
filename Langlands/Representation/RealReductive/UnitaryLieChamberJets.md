# Boundary jets of weighted Lie orbital integrals

Ordered angle chambers are convex and cover the regular set. Every chamber has
the zero angle vector in its closure, as shown by scaling a vector whose
coordinates are the ranks in the chamber ordering.

For a Haar measure and a smooth compactly supported test on the ambient
matrix space, the derivative of the order $k$ Fréchet jet has norm bounded
by the order $k+1$ estimate from `UnitaryLieUniformDerivativeBounds`. The mean
value inequality makes the jet Lipschitz on the intersection of its chamber
with a closed ball. The filter approaching a point in the chamber closure is
Cauchy and eventually lies in such a ball. Its image under the jet is also
Cauchy, and completeness gives the limit `unitaryLieChamberJet`.

Evaluation on the collision directions gives a limit of the collision
derivative at zero through each chamber. If all chamber limits have a common
value, the finite chamber covering gives convergence through the regular set.
