# Mixed moments of the chamber collision distribution

The covector `unitaryLieConeTrace` sums the traces of the Hermitian
coordinates on the positive semidefinite cone. The angles
`unitaryLieConeTraceAngles` take the two signature signs as values. Their
imaginary diagonal represents this covector under the negative real trace
pairing. Positivity on the cone is open, and regular angles are dense.
Together these facts give a regular positive diagonal trace parameter.

Fix a source chamber containing a point in the positive angle cone and let
\(T\) be its collision distribution. For any regular positive diagonal trace
covector \(\ell\), scalar test \(\psi\), and real covectors
\(v_1,\ldots,v_j\) with \(j>0\), the theorem
`unitaryLieChamberCollisionDistribution_eq_zero_of_cutoffMoment` proves
\[
 T(F)=0
 \qquad\text{if}\qquad
 F(X)=\left(\prod_{r=1}^j v_r(X)\right)\psi(\ell(X))
 \quad\text{on the positive semidefinite cone}.
\]
Here \(F\) is any smooth compactly supported test with the displayed
restriction.

A compact scalar primitive of \(\psi\) on \((-1,\infty)\) is obtained by
integrating from a point beyond its support and multiplying by a bump that is
one wherever that primitive can be nonzero in the half-line. Iteration gives
a scalar test \(\phi\) with \(\phi^{(j)}=\psi\) on the half-line, which
contains every \(\ell(X)\) in the cone. The cutoff derivative formula in
`UnitaryLieChamberCutoffJets` identifies \(T(F)\) with the mixed derivative of
the cutoff transform for \(\phi\). Local constancy from
`UnitaryLieCutoffDualConstancy` makes that derivative zero.
