# Proof of orbital descent on an exponential chart

`fiberChart` restricts $e$ to the inverse image under $i$ of the open ball of convergence of the exponential series. Positivity of the radius gives the neighborhood of zero. For $\xi,\eta$ in this source and any $j\in H$, conjugation by $\rho(j^{-1})$ is an algebra automorphism. It commutes with the exponential by `map_exp_sub_one`. The element $i(j^{-1}\cdot\xi)$ belongs to the saturation of the ball under algebra automorphisms. Thus `exponentialConjugacy` gives

$$j^{-1}e(\xi)j=e(\eta)\quad\Longleftrightarrow\quad j^{-1}\cdot\xi=\eta.$$

Combining this with `fiberCentralizers` identifies all twisted transporters. The same equivalence gives the chart domain condition by taking $\eta$ to be the inverse chart image of a conjugate in the target. Taking $\eta=\xi$ identifies the ordinary centralizer with the stabilizer. For a closed orbit, `Weighted.RationalLie.closedOrbitEmbedding` therefore gives the required closed embedding of the left quotient. The measure part of `fiberCentralizers` and the given twisted normalization supply the other fields of `ChartOrbit` and the measure preserving isomorphism.

Given a test supported in the smaller source, `GermDilation.transport` and `chartTransport_eq` give its transport by $e$. A point in the support of this transport has inverse chart image in the original test's support, so the same function also satisfies `InChart` for the restricted chart. On the centralizer quotient its pullback is exactly the Lie test composed with the orbit map, by equivariance inside the chart and vanishing outside. The closed embedding gives compact support. Apply `twistedOrbitalDescent` and the unit integral of the first factor to get the formula.

For the vanishing assertion, a nonzero value on the twisted orbit would give a presentation by `TwistedFibers` with second coordinate in the support of the transport. This would exhibit a twisted conjugate in the image of the smaller chart, contradicting the hypothesis.
