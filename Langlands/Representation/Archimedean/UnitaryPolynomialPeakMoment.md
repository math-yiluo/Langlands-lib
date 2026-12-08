# First moments of unitary polynomial peaks

The squared Frobenius distance from \(k\in U(n)\) to the identity is
\(2(n-\operatorname{Re}\operatorname{tr} k)\). For \(B>0\), the peak
`polynomialPeak B` is \(1-d(k,1)^2/(2B)\). Its \(t^4\)-th power has
positive Haar mass when \(B\) dominates the squared distance everywhere
and \(B\geq (2n)^2\). For \(n,t>0\), the first moment of the normalized
power, with distance \(d(k,1)\), is bounded by \(C/t\).

The proof partitions the real and imaginary parts of the entries into a
finite grid, using the entry norm bound for unitary matrices. Points in
one grid cell are within Frobenius distance \(2n/m\). Left multiplication
is a Frobenius isometry, so the grid gives a cover by translates of the
identity ball and a Haar mass lower bound of
\((2m+1)^{-2n^2}\). At \(m=t^4\), the peak power is at least \(1/2\) on
this ball by the Bernoulli inequality, which gives a polynomial lower
bound for its integral. Outside the ball of radius \(2n/t\), the power
has Gaussian decay in \(t\), and the exponential series bounds this
contribution after normalization.

The concentration argument follows `OrthogonalPolynomialPeakMoment`
with both real coordinates of each complex entry included in the grid.
