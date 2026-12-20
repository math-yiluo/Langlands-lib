# Proof of comparison on the integral models

`modelComparison` implements the \(r\) step of the restricted form
of Waldspurger §5.7 for `ProjectionNode`.

Write \(y\) for the covering base point. Applying the rational
extension equivalence and the two base point identities in the
geometric projection gives \(x_0=z+dq(y)\) in the original Lie kernel.
Move to \(E\) and conjugate by \(q(h)\). The adjoint action fixes
the central term, and the differential commutes with scalar change
and the adjoint action. The covering term becomes the differential
of the conjugate by \(h\). Naturality of the kernel functional
identifies the coordinates of rational points before and after
extension. This also restricts `CoverCoordinates` back to \(F\).

The map from a kernel vector to its extended cotangent functional is
additive by linearity of the kernel identification, composition and
the scalar extension equivalence. Evaluation on the toral generators
therefore gives the splitting by `centralPull`. Evaluation on the root
generators and vanishing for the central term and the conjugate of
\(x_0\) gives vanishing for the conjugate of \(y\).

Apply `RetainsUnit` to this splitting and the identity identification
of the initial character lattice. This gives positivity, integrality
and the test identity. `modelLatticeTopology` gives compact openness
on the original side. In `lieComparison`, at each pair of matching
rational representatives, use the stabilizer identification it
supplies and apply `normalizedHaar` to the given measures. This gives
the required equality with the two model lattices as unit sets.
