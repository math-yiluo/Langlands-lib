# The negative-line ball of the norm-one group

In the distinguished factor of signature \((r,1)\), a column of negative
Hermitian square has a nonzero last entry. Dividing by that entry gives
\((z,1)\) with \(\sum_i |z_i|^2<1\). `harrisNegativeBallSet` is this open
convex subset of the affine coordinates. The squared norm is `harrisBallNormSq`. The lemmas `harrisBallNormSq_nonneg` and `continuous_harrisBallNormSq` give its nonnegativity and continuity. Convexity follows from its
linear identification with the open unit ball for the Euclidean norm.

The equation for the actual norm-one group implies that the distinguished
matrix preserves the signature pairing. Applying the matrix to \((z,1)\)
and dividing by the new last entry gives `harrisBallAction`. Multiplying
nonzero column representatives by scalars leaves their normalized
coordinates unchanged, which proves the action law.

`harrisUnitaryCompact_eq_ballStabilizer` identifies the stabilizer of the
origin with the subgroup in the Harris pair. The signature commutation
equation forces the off-diagonal entries in the last column to vanish.
Conversely, if the last column is supported on the last coordinate,
Hermitian orthogonality of the columns forces the corresponding off-diagonal
last row entries to vanish as well. This gives the signature commutation
equation.

For transitivity, `harrisBallSection` lifts each point of the ball to a
matrix of multiplier one. Put \(h=\sqrt{1-\sum_i |z_i|^2}\) and
\(v=(z,1+h)\). Its Hermitian square is \(-2h(1+h)\). The rank-one matrix
with column \(v\) and row \(v^*J\) squares to the Hermitian square times
itself, and is fixed by the signature adjoint. The reflection obtained
by subtracting twice this matrix divided by the Hermitian square from
the identity is therefore a signature unitary. Its last column is
\(-h^{-1}(z,1)\). In the other factors the lift is the identity.

The fractional formula is smooth on the open set where the last
coordinate denominator is nonzero, and the section has smooth matrix
coordinates on the ball. The orbit map descends to
`harrisUnitaryDomainHomeomorph`. Its inverse sends a point to the class
of its lift by `harrisBallSection`.

These are matrix coordinates for the homogeneous space in Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition, VII.2, printed p. 139. The source ID is
`borel-wallach-2000-continuous-cohomology-2nd-ed` and the retained PDF SHA-256
is `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
