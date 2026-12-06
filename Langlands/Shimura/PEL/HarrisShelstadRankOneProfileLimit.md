# The missing interval in the rank-one orbital profile

Multiplying a trace-zero element of \(\mathfrak u(1,1)\) by \(-i\)
gives a matrix of the form
\(\begin{pmatrix}x&z\\-\bar z&-x\end{pmatrix}\), whose characteristic
polynomial is \(T^2-q\) with \(q=x^2-|z|^2\).
Fix a bound \(R>0\). For a continuous radial test profile
\(F(x,r)\) uniformly Lipschitz in \(r\), integrate its values along the
two level sets in the axial coordinate over \([-R,R]\). At \(q=-t^2\),
the radius is \(\sqrt{x^2+t^2}\). At \(q=t^2\), the radius is
\(\sqrt{x^2-t^2}\) and the axial interval \((-t,t)\) is absent.

`harrisShelstadRankOneProfileLimit` proves that, as \(t\) tends to zero
from above, the elliptic profile minus the split profile, divided by
\(2t\), tends to \(-F(0,0)\). Where both profiles are defined, the
difference of the radii divided by \(2t\) is \(t\) divided by their sum.
It is bounded by one and tends to zero at each fixed \(x\ne0\).
Dominated convergence gives zero for the normalized difference on this
region. The integral over the excluded interval, divided by its length,
converges to \(F(0,0)\) by rescaling to \([-1,1]\).

`norm_rankOneProfileDifference_le` gives a bound that is uniform in
\(t>0\). If \(F\) is continuous, \(L\)-Lipschitz in \(r\) for each
\(x\), and bounded in norm by \(M\), then the normalized difference
\((2t)^{-1}\) times the elliptic minus split profile has norm at most
\(2RL+M\) for every \(R\ge0\). Off the interval \((-t,t)\) the two radii
differ by at most \(2t\), which contributes \(2t\cdot L\cdot 2R\). On
the interval the split integrand has norm at most \(M\) over a length at
most \(2t\). This bound lets the limit be taken uniformly over a family
of profiles whose constants tend to zero.

`harrisShelstadRankOneProfileLimit_of_split_vanishing` deduces the
elliptic profile limit when the split profile vanishes near the
collision. These profile statements concern integrals in the axial
coordinate. Identifying them with orbital integrals requires the orbit
parametrizations and the comparison of quotient measure densities.
