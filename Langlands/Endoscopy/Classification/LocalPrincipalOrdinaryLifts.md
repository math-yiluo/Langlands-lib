# Signed orderings on ordinary classical tori

`PrincipalCuts.OrdinaryLiftsStatement` gives sufficient conditions for the
ordinary lifts in `SignedNormChambersStatement`. This is a derived matrix
step for the principal Levi comparison of Xu (2017), Appendix A, pp. 946–950.
The distinction between the two orientations in even dimension is expressed
by the sign of a permutation.

`ordinaryMatrices` uses `SplitBC.points` for the symplectic and odd
special orthogonal families. In the even special orthogonal case it uses
`PreservesPairing` for the antidiagonal with all coefficients one and
requires determinant one. The linear case of the predicate allows all
matrices and is excluded from the lifting statement.

In characteristic zero, assume the geometric representation contains the
indicated matrix group, the shift of the origin lies in the geometric Levi,
and the value and representation agree at the point in question. Its
diagonal is given by paired entries ordered by a permutation $\tau$
commuting with reversal. Outside the even family take $\tau=1$.
Then the point displays the paired diagonal. In types B and C each signed
assignment lifts to a geometric Levi point. In even special orthogonal
coordinates the same conclusion holds when
$(-1)^{\#\mathrm{flips}}=\operatorname{sgn}(\tau)$. This suffices to use
one orientation for the matching parity or both orientations for all
assignments. Rationality and the choice of available orientations are
separate inputs.
