# Integrability away from the Weyl fixed point

`HasLineTail` gives integrable majorants with summable integrals on the
whole real line. The domination is required only where $|t|\ge 1$.
`PoleLocal` records absolute summability of the values at zero and summable
bounds on the first differences from zero divided by $|t|$ on the unit
interval. It follows from continuous differentiability if only finitely
many lines contribute there, by compactness and the mean value inequality.
`PoleLocal.numerator` combines these estimates for a continuous family by
adding a constant majorant supported on $[-1,1]$ to the tail majorant.

`DiagonalExpansion.tail` uses two large truncation radii $R$ and $R+2$.
Suppose that the norms of the two cross coefficients are bounded by the
norm of the equal-sign diagonal $a$. When $|t|\ge 1$, the whole oscillatory
term at either radius has norm at most $\lVert a\rVert/|t|$. The increment
of the linear term is $4a$ and the derivative term cancels. Hence the norm
of the difference of the two truncated diagonals majorizes $\lVert a\rVert$
on this region. Its integral is summable by the definition of the expansion.

`WeylCutoff.tail` applies this argument to a single pairing with these
bounds. `WeylCutoff.numerator` uses two such tail estimates and a bound by
the sum of the two majorized norms to handle a mixed Weyl coefficient,
given the local condition on that coefficient.
