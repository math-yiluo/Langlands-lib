# Uniform tempered character estimates on bounded Cartan phases

For regular elliptic parameters with each coordinate in \((-2\pi,2\pi)\),
`HarrisNormOneUniformEllipticBoundStatement` bounds the discriminant-weighted
tempered character by a single constant. For regular positive split parameters
in the same phase box, `HarrisNormOneUniformSplitBoundStatement` gives an upper
bound \(B(1+t)^N\), where \(t\) is the real split coordinate. The split family
allows a fixed Witt-diagonal translate whose entries have modulus one and agree
on every pair of equal boost weight at each place.

The diagonal eigenvalue formulas identify the walls in the corresponding
phase space. Along the positive split ray, eigenvalues on distinct boost
weights have distinct moduli. For equal weights, equality of eigenvalues is
equivalent to equality of imaginary exponentials of the two angles, since
the translating entries agree. The same test applies to all pairs of distinct
indices at a place for the elliptic family. Each difference is linear and has
absolute value less than \(4\pi\) in the angular box. The finite convex cover
from `exponentialPhaseChambers` gives open preconnected sets of regular
parameters. Apply the elliptic or split chamber estimate on each nonempty
set with the closed angular box as compact parameter range. Summing the
nonnegative constants and taking the largest of the natural-number exponents
gives the uniform bounds.
