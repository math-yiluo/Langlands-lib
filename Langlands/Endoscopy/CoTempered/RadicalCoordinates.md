# Testing the two Weyl integrals at the identity

`MainDiagram.RadicalCoordinatesStatement` spells out the change of
variables for Step 3 of Theorem 6.5.1 in Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, pp. 115–116. It is a consequence
of the reflection geometry and the integral definition in §1.7.

Write $N$ for the maximal radical and $N_0$ for the radical after
refinement. The same element $u\in N$ represents points of the two left
quotients
$$
  (w N w^{-1}\cap N)\backslash N,\qquad
  (w N_0 w^{-1}\cap N_0)\backslash N_0.
$$
`Reflection.maximalPoint` and `Reflection.refinedPoint` are these maps.
Given a measure $\mu$ on $N$, push it forward by each map. The statement
gives a measure-preserving homeomorphism of the two quotients carrying
the first representative to the second. Any normalization of $\mu$ is
thus carried unchanged through the refinement. The statement leaves the
choice of $\mu$, including the identification with self-dual root
coordinates, to the application.

For either parabolic take a smooth inducing representation and an
intertwiner $J$ to the induction of its Weyl translate. The assertion that
$J$ realizes the Weyl integral for the corresponding pushforward measure
is equivalent to the following formula for every section $f$,
$$
  (J f)(1)=\int_N f(w^{-1}u)\,d\mu(u).
$$
The integral is a smooth weak integral. It requires absolute convergence
and equality after every smooth dual test for the inducing representation.
The criterion applies to the two operators separately. It neither assumes
nor concludes that the integrals converge for an arbitrary parameter.
