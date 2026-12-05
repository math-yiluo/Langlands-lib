# The polynomial domain of the infinitesimal ball action

The polynomial domain is the algebraic sum of the homogeneous degrees in
invariant \(L^2\). The identity `iSup_ballHomogeneousDegree` identifies this
sum with the complex span of the weighted scalar polynomials times constant
vectors.

Let the Levi action be regular, and suppose the section weight agrees with
its value on `ballLeviTrivialization`. Along a real matrix curve preserving
the Hermitian form and starting at the identity, assume the curve and its
inverse have entrywise derivatives \(X\) and \(-X\). The derivative of the
orbit of every vector in the polynomial domain then belongs to the domain.
On the spanning vectors it is given by `ballWeightedPolynomialTangent`,
which stays in the domain by the weighted polynomial derivative formula.
Span induction extends this to all polynomial vectors.

The derivative along the curve defines `ballPolynomialOrbitDerivative`, a
complex-linear endomorphism of the domain. The sum and scalar
multiplication rules for derivatives and uniqueness of the \(L^2\)
derivative establish complex linearity in the vector.
