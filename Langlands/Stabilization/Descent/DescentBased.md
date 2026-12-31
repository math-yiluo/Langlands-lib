# Based lifts before rational realization

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.5.2, p. 814, start with a normalized pair and a geometric lift of its
torus coordinate. They prescribe the Galois action on the maximal torus
of the connected centralizer by the Weyl cocycle. `DescentBasedStatement`
is a derived step toward this construction, using the positive parameters
of `TwistedElliptic.MWParameters` from VII.1.1, pp. 749–750.

Fix a positive parameter \(p=(\mu,\omega)\) and a geometric torus point
\(q\) representing \(\mu\). In the chart of the twisted inner form \(D\),
`DescentBased.Lift` asks for a representative \(n_\sigma\) of
\(\omega(\sigma)\) carrying \(\sigma q\) by twisted conjugation to
\(z_\sigma q\) and preserving the induced Borel. No ambient rational
representative is required.

The assertion gives locally constant choices. Each map
\(g\mapsto n_\sigma\sigma(g)n_\sigma^{-1}\) preserves membership in the
geometric identity component. Write
\(d(n)_{\sigma,\tau}=n_\sigma\sigma(n_\tau)n_{\sigma\tau}^{-1}\).
For any choices this defect lies in the ambient torus, by the Weyl cocycle
law. After division by the central defect of \(D.u\), it belongs to the
geometric stable centralizer \(I_q\). The central correction accounts for
the translation \(z\) in the twisted descent equation.

On the ambient torus the maps give an action independent of the lifts,
with locally constant orbits. The action restricts to the intersection
with the connected centralizer by the membership assertion. The statement
does not extend the action to the whole connected group or assert that
the uncorrected lifts form a cocycle.
