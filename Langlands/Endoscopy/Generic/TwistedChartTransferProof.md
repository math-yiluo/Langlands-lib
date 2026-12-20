# Passing from chart orbits to twisted matching

`twistedChartTransfer` proves `TwistedChartTransferStatement`. Write \(R_n=\mathrm{regularDilation}(k,t_n,\varphi)\). The proof first uses `GermDilation.small` to put the support of the rescaled Lie test inside the chart. `GermDilation.transport` supplies a group test with the required zero extension, and `chartTransport_eq` identifies it with the test in the tensor lift. Intersect this eventual support condition with the assumed eventual Lie matching identity for all \(i\). This gives a single threshold independent of the stable class, even when there are infinitely many stable classes.

On a chart orbit the ordinary orbital integrand of this group test equals the Lie test composed with the orbit map. This follows from equivariance inside the chart and the two support bounds outside it. The closed embedding gives compact support on the quotient, and both integrals use the same measure `p.quotient`. Consequently \(O_{p.m}(b)=p.\mathrm{eval}(R_n)\) for the transported test \(b\).

Expand the Lie matching sum, distribute the common scalar, and compare each summand. For `none`, the Lie summand is zero. The class misses \(\iota(V)\) by `ChartOrbit.Compatible`, so the vanishing clause of `twistedOrbitalDescent` gives zero on the twisted side as well. Otherwise rewrite the representative and its measure normalization and use the supplied centralizer isomorphism. The same descent theorem gives the ordinary orbital integral multiplied by \(\delta^{-1}\) since the first test has mass one. The hypothesis on the transfer factor therefore gives
\[
 c\sqrt{\delta}\sqrt{\tau}\,\kappa_{ir}\,\delta^{-1}p.\mathrm{eval}(R_n)
 = c\frac{\sqrt{\tau}}{\sqrt{\delta}}\,\kappa_{ir}\,p.\mathrm{eval}(R_n),
\]
using positivity of \(\delta\). Summing over the finitely many representatives for \(i\) gives `T.Matches` with intermediate forms \(c(\sqrt{\tau}/\sqrt{\delta})U_{n,i}\).
