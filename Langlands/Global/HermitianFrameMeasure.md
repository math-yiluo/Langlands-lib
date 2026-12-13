# Measure on the real unit chart of a Hermitian fiber

This gives a measure interpretation of `frameIntegral` from `HermitianFrameDiscrepancy`. Write $A=\mathbb R\otimes_{\mathbb Q} B$, $W$ for its skew subspace and $q(x)=\sigma(x) a x$ for the real line form. For a rational symmetric level $i$ we use its real image in the formula
$$
(x,w,y)\longmapsto (x,y,\sigma(y)^{-1}((i-q(x))/2+w)),\qquad
(x,w,y)\in A\times W\times A^\times.
$$
`frameMeasure` pushes the product of the three coordinate measures along this continuous map. By `hyperbolicValue_skew_last` the resulting triples almost surely have Hermitian value $i$ and invertible middle entry.

For a compact set of triples inside the unit patch, the first projection and `hyperbolicSkew` give compact bounds on $x$ and $w$. The unit embedding gives a compact bound on $y$ in the unit group. The preimage is closed inside the product of the bounds, hence compact. Thus a continuous test with compact closed support inside the patch is integrable for the chart measure with Haar factors.

`integral_frameMeasure` applies to any complex test integrable for that measure. The pushforward formula and Fubini's theorem give the three iterated integrals defining `frameIntegral`, using the inner product integral formula for almost every $x$.
