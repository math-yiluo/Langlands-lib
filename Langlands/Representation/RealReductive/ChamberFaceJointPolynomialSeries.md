# Joint logarithmic series on the closed complementary chamber

`chamberFaceRealComplementaryDomain` takes the real slice of the parameter domain at zero central coordinates.

The theorem `ParabolicPair.exists_chamberFaceJointPolynomialSeries` starts
with an active face series whose polynomial evaluations are holomorphic in
the face parameters. Assume its scalar value at real points agrees with the
function of the chamber expansion. Fixing the compact factors, the theorem
produces joint polynomials on the real nonpositive part of the complementary
parameter domain and an absolutely convergent joint expansion for all real
active coordinates below a common threshold. Their degree is bounded by the
chamber degree, and their support lies in the image of the chamber exponents
under the normalized joint weight map. At strictly negative complementary
parameters, each joint term is the exact sum over its chamber fiber for
every real joint coordinate.

The strictly negative parameters are dense in the nonpositive parameters of
the real tube. On these regular slices, the joint chamber fibers give a
finite representation of each active polynomial evaluation. The evaluations
are continuous in the real complementary parameters by holomorphy.
`exists_logarithmicJointReconstruction` therefore extends the finite
representation and the support bound, and establishes the joint absolute
series on the closed complementary region.

This is the passage from regular complementary points to singular ones in
the standard-face expansion of Casselman and Miličić, *Asymptotic behavior
of matrix coefficients of admissible representations*, Duke Mathematical
Journal 49 (1982), §6, implemented using finite interpolation on the
holomorphic parameter domain.

`exists_chamberFaceJointPolynomialSeriesWithBounds` retains compact
parameter bounds if the given active series has them on all compact
subsets of its parameter domain. At each fixed central point the real
complementary parameters map continuously into the complex parameter
domain, so a compact set of them has compact image. Pulling back the
active majorants along this map supplies the hypothesis of the joint
reconstruction estimate.
