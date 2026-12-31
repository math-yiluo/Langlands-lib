# Orbital measures on the full product of components

Let $V$ be a finite set of places of a number field containing every
archimedean place. Choose a component at each place and a point $x$ of
the corresponding central height domain, strongly regular at every
place. Let $P$ be a `HaarFamily` for this domain and $n_v$ a local
quotient measure at $x_v$ satisfying `P.LocalAt` for each $v$.

Write $\rho_v$ for the orbital image of $n_v$. Each $\rho_v$ is finite
on compact sets and gives some measurable set strictly positive finite
mass. For a quotient measure $m$ at $x$, let $\rho$ be its orbital
image on the height domain and $e$ the inclusion into the full product
of the local groups. `HaarOrbitProductStatement` identifies each of
the following conditions with the Weil normalization `P.At m`.

* The pushforward $e_*\rho$ equals the product of the $\rho_v$.
* For all measurable sets $S_v$ in the local groups,
  $$\rho\left(e^{-1}\left(\prod_v S_v\right)\right)=\prod_v\rho_v(S_v).$$

This is a measure formulation of the compatibility needed when passing
between local orbital integrals and the finite product in Arthur,
*A stable trace formula I. General expansions*, §1, pp. 16–22,
(1.4), (1.6), (1.7). The height condition is imposed on the original
point and the global orbit. It does not require an independent choice
of height domain at each place.
