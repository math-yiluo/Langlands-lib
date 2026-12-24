# The limiting measure in real coordinates

`FaceChartLimitStatement` concerns one relatively compact piece in the reduction of J. Arthur, *The local behaviour of weighted orbital integrals* (1988), (6.4) and Lemma 6.1 on pp. 252–254, and the measure argument in Corollary 6.2 on pp. 255–256. The input is a `FaceChart` with the original real root corrections. Assume the geometric test coroots are collinear with their roots and each of the geometric, real and twisted systems admits unique decomposition into positive multiples of indivisible roots.

With $dm$ the product measure of the chart, there is one complex density $v\in L^1(dm)$ independent of $f$ such that for every continuous test on the real group the regular integrals in the chart converge to
$$
\int v(u) f(q(0,u))\,dm(u).
$$
Both the regular integrals in the chart neighborhood and this limiting integral converge absolutely. If $|f(q(0,u))|\le B$ almost everywhere, the absolute value of the limit is bounded by $B\int|v|\,dm$. Thus this piece is represented by a density before pushing forward along the limiting group map. Identifying the pushforward measure class with that on the induced union of orbits and obtaining the coordinate decomposition of the full centralizer quotient are separate geometric steps.
