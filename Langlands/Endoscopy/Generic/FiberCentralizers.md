# Centralizers from a tensor fiber formula

`FiberCentralizersStatement` concerns a topological group $G$ with automorphism $\theta$ and a closed embedding $\iota:H\to G$ fixed pointwise by $\theta$. Both groups are Hausdorff, locally compact and totally disconnected, with their Borel structures. Assume that $H$ is second countable and give it a two-sided Haar measure $\nu$. Suppose a bilinear tensor push on Schwartz–Bruhat tests satisfies `TwistedFibers` on $V\subset H$ with nonzero factor $\delta$.

For $m,n\in V$, the equation
$$x^{-1}\iota(m)\theta(x)=\iota(n)$$
holds exactly when $x=\iota(j)$ with $j^{-1}mj=n$. In particular $\iota$ identifies the ordinary centralizer of $m$ in $H$ with the twisted centralizer of $\iota(m)$ in $G$ by a topological group isomorphism. For **every** two-sided Haar measure on the twisted centralizer, the conclusion supplies a measure on the ordinary centralizer making this isomorphism measure preserving and a quotient measure normalized against $\nu$ and that centralizer measure.

This is an internal consequence of the fiber formula used in `TwistedOrbitalDescent`. Compact open tests distinguish a coset disjoint from the embedded group, so the formula itself forces the transporter assertion. Quotient measure existence then supplies the normalization. This provides the centralizer comparison in `ChartOrbit.Compatible` for the tensor lifts in `SignedCalibration`. The orbit charts, representatives and transfer factors in that condition require separate verification.
