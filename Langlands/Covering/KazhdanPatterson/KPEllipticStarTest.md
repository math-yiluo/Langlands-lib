# Elliptic matching tests with nonzero linear trace

`kpEllipticStarTest` proves `KPEllipticStarTestStatement`. Work over a nonarchimedean local field of characteristic zero containing the specified primitive root of unity, with positive rank and degree. Assume the Hilbert pairing or its inverse, the torus formula for the twisted cocycle and local splitting data.

Given Haar measures on the field units and the linear group, a single Haar measure on the covering center works for every faithful coefficient character and every irreducible admissible essentially square-integrable linear representation whose scalar character kills the degree-th roots of unity. There are centrally matching Schwartz–Bruhat functions with nonzero linear trace. Both have regular elliptic support, measured upstairs by projection. The covering function projects to elements whose determinants are powers of the given degree. The linear function is its star pullback.

## Derivation

`kpRegularStarPullbackTest` supplies the measure and matching for pullbacks. Smoothness and irreducibility give an open kernel for the scalar character. Choose an elliptic power with nonzero weighted sum by `kpEllipticStarNonvanishing`. Shrink a sheet at the corrected star into the open determinant-power and regular elliptic loci. By `kpRegularStarDistribution`, the pullback of a sufficiently small compact open indicator on this sheet has trace which, after multiplication by the discriminant and degree factors, equals the projected volume times the weighted sum. The projected set is nonempty, compact and open, so this product is nonzero.

Finally, a nonzero pullback value requires a nonzero term above the corresponding power. This power is regular elliptic, so `kpTrace_elliptic_of_power` gives regular ellipticity of its root.
