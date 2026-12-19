# Regular approximations of anti-genuine covering tests

Write $p$ for the projection of the pure archimedean cover, $W$ for `kpArchRootWeyl` and $P$ for the signed weighted pullback `kpArchRegularPullback`. Define
\[
c_m(g)=\operatorname{smoothTransition}(m\lVert W(g)\rVert-1).
\]
The scalar lies in $[0,1]$, increases weakly with $m$, is conjugation invariant, and is eventually one at every element regular semisimple at all infinite places.

`KPArchRegularApproximationStatement` uses the Lie atlas lifted from the mixed real and complex matrix coordinates. Given any smooth compact covering test $b$ transforming on the left by the inverse coefficient character, it asserts the existence of smooth compact covering tests $d_m$ and smooth compact ordinary kernels $u_m$ with
\[
d_m(x)=c_m(p(x))b(x),\qquad u_m(g)=P(d_m)(g)=c_m(g^n)P(b)(g).
\]
Each $d_m$ obeys the same character law, has closed support contained in that of $b$, and projects on that support to regular semisimple matrices in every infinite coordinate. For every Borel Haar measure on the covering group and every locally integrable complex function $\Theta$ there, the integrals of $d_m\Theta$ converge to the integral of $b\Theta$.

The construction uses the Weyl factor on the regular set and the vanishing of the transition in a neighborhood of each singular projection. Regular-support transfer supplies $u_m$. The convergence is motivated by Haar nullity of the singular locus and dominated convergence. The statement gives no convergence assertion for full spectral sums or for pairings of the ordinary kernels.
