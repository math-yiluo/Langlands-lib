# Reduction of the Harris elliptic limit to diagonal points

`HarrisShelstadDiagonalEllipticLimitStatement` restricts the Harris version of
Shelstad's Lemma 2.9.3 to sequences whose placewise matrices and limit matrices
are diagonal in the chosen signature charts. The stable orbital integrals,
compact-form volumes, and compact-form sign are those of
`HarrisShelstadEllipticLimitStatement`. The diagonal restriction concerns the
points indexing the stable classes. Their ordinary conjugacy class
representatives are still arbitrary. [Shelstad, §2.9](https://sites.rutgers.edu/diana-shelstad/wp-content/uploads/sites/189/2019/11/shelstadorbintegendoslindist.pdf)

`harrisShelstadEllipticLimit_of_diagonal` derives the unrestricted formula from
the diagonal formula. At multiplier \(c\), ellipticity puts every eigenvalue
\(z\) on the circle \(|z|^2=c\). An eigenbasis at each real place gives a
stably conjugate diagonal point. The diagonal matrices satisfy the similitude
equation at multiplier \(c\), and the placewise changes of basis give a single
conjugator in the complex splitting.

The diagonal entries at fixed \(c\) range over a compact product of circles.
Passing to a further subsequence yields a limit of the entries. The
corresponding real points converge because the matrices and their inverses
converge in the units embedding. At each place, continuity of the determinant
identifies the characteristic polynomial of the diagonal limit with that of
the original limit. Semisimplicity of the original limit lets us diagonalize
it, and equality of the root multisets matches the two diagonal lists by a
permutation. This gives stable conjugacy even when roots repeat.

For each diagonal point, the proof uses the original representatives and
orbital measures. Normalization by the positive real scalar preserves the
equality of characteristic polynomials, so the definite model and its
measure can also be reused. The compact-form sign agrees at the two limits by
stable invariance. Applying the diagonal formula to each further subsequence
then gives the required convergence of the original sequence.
