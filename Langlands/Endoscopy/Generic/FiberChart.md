# Orbital integrals of the original tensor lift on a small chart

`FiberChartStatement` starts from `TwistedFibers` for a closed embedding $\iota:H\to G$ fixed pointwise by $\theta$. The two groups are locally compact, totally disconnected and Hausdorff with Borel structures, and $H$ is second countable. The Haar measures on both groups are two-sided, the ambient measure is inversion invariant, and the first tensor factor has integral one. The fiber factor $\delta$ is nonzero.

Suppose $H$ acts continuously on a locally compact Hausdorff space $X$ with distinguished point $0$. Assume a faithful realization $\rho$ of $H$ in a complete finite dimensional normed algebra over a proper ultrametric field of characteristic zero. A continuous injection $i$ of $X$ into that algebra takes $0$ to $0$ and intertwines the action with conjugation. The chart $e$ around $0$ satisfies $\rho(e(v))=\exp(i(v))$ and takes its source into the fiber domain.

There is a common smaller chart $f$ around zero agreeing with $e$ there. Between any two points of its source, twisted transporters of their images under $\iota e$ are precisely the images of transporters for the action on $X$, with the inverse action convention. For a point $\xi$ there with closed orbit, put $m=e(\xi)$. Given normalized twisted centralizer and quotient measures at $\iota(m)$, the result supplies a `ChartOrbit` for $f$ at $(m,\xi)$ whose centralizer measure pushes forward to the given one. For every test $\varphi$ supported in the smaller source,

$$O^\theta_{\iota(m)}(\operatorname{tensorLift}(e,P,u,\varphi))=\delta^{-1}\,p.\mathrm{eval}(\varphi).$$

The twisted orbital integral is zero for every class missing the image of the smaller source, for any quotient measure. Both assertions use the original chart in the tensor lift.

This is an internal reduction for `TwistedChartTransfer` and `PrincipalRows`. Injectivity from `UnitConjugation.exponentialConjugacy` on the conjugates of the convergence ball gives the chart conditions even for unbounded conjugators. `FiberCentralizers`, the closed orbit embedding and `TwistedOrbitalDescent` then give the measure comparison. The result does not select rational representatives or compute transfer factors.
