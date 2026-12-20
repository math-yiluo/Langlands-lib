# Compact regularity and the two adjacent limits

`HasCompactRegularWallLimit` packages the geometric and coefficient data
for one application of the adjacent limit identity. The real root triple
has compact inverse Cayley Cartan and its original split part agrees with
the split part of the parabolic. The quotient of the zero Levi by the wall
extension is finite. Adjoining the inverse Cayley root to a set of other
roots gives a positive system in which that root is simple. The parameter
is dominant for this system, analytically integral after the half-sum
shift, zero on the wall and regular on compact roots. The coefficient is
an `IsWallLeviLimit` with these data, including its scalar on the wall
sign. Other singular roots are allowed.

On a connected group satisfying `IsConnectedRealPoints`, normalized
induction of this coefficient with zero exponent is the orthogonal sum
of two unitary fine limits. `exists_adjacentLimits_of_wallLeviLimit`
retains their parameter and both chambers. The index `true` uses the
original system and `false` uses the system obtained by reversing the
wall root. The summands may have any common Hilbert universe, independent
of the inducing representation.

The proof starts with the translated model supplied by
`exists_adjacentSum_of_regularOnCompactRoots`. Isometric uniqueness of
connected limits in different Hilbert universes gives an equivalence on
the connected subgroup of the zero Levi. The shared scalar on the extra
involution makes this an equivalence on the wall extension, hence on the
finite-index induced coefficients and on the normalized inductions.
`exists_fineLimitSum_of_regularOnCompactRoots` transports each irreducible
summand to the chosen universe. Its exact limit data persist by
`IsLimitOfDiscreteSeries.exists_model` and compact regularity implies
fineness. The isometries of summands preserve the orthogonal decomposition.

`hasFineInductionSum_two_of_wallLimit` uses the full Levi to realize these
two summands as irreducible inductions of fine basic data.
`hasCayleyDecomposition_of_wallLimit` converts fineness to the singular
coroot condition on full real points.
