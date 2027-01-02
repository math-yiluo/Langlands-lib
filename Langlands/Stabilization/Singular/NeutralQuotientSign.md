# Sign of a semisimple centralizer under an induced central quotient

Suppose $p:H\to G$ is an fppf quotient of connected reductive groups over a field of characteristic zero by a central induced torus. For a semisimple $x\in H(F)$ with image $y$, `NeutralQuotientSignStatement` asserts
$$
  e(H_x^\circ)=e(G_y^\circ).
$$
Here $e$ is the vanishing test on the two-torsion Brauer class used by `groupSign`. The full centralizers may be disconnected. The assertion applies to a z-extension and also to induced central quotients without the simply connected derived group hypothesis.

This is a consequence of the central quotient property in Kottwitz, *Sign changes in harmonic analysis on reductive groups* (1983), p. 292, Proposition (2), using the neutral preimage identity of `RationalComponentRatioStatement` and the reductivity of the neutral semisimple centralizers. It compares just the signs. Component indices in orbital sums are separate factors.
