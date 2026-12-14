# Detecting integral matrix automorphisms by rational isometries

For a number field $F$, `rationalMatrixFamily` maps a rational matrix into all completions above a rational prime $q$. For one such completion $F_w$, `PreservesIntegralIsometries` asks an $F_w$-algebra automorphism of the matrix algebra to carry each rational antidiagonal isometry to an integral matrix at $w$ whenever the isometry and its inverse are integral throughout the fibre above $q$.

`eventually_integral_of_isometries` gives a finite exceptional set depending only on $F$ and the matrix size. At every other prime, for every $w$ and every automorphism satisfying this test, all integral matrices have integral images.

## Origin and proof

This criterion is derived from `single_mem_of_antiDiagonalIsometries` in `HarrisClozelOrthogonalGenerators`. Form the rational subalgebra of matrices whose images are integral at almost all primes uniformly over places and automorphisms satisfying the test. The restricted product condition for finite adeles handles rational scalars, and entrywise it handles each fixed isometry and its inverse. Thus the subalgebra contains every matrix unit. Taking the finite intersection of the corresponding cofinite sets gives simultaneous control of the units. Linearity and the expansion in matrix units then give the result over each local integer ring.
