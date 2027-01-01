# Choosing corrections on twisted Levi classes

`RealClassCorrectionsStatement` reduces the two perturbation limits
separately to a set of representatives. It concerns the original formula
of Mœglin–Waldspurger II.1.2(2) and the modified formula of II.1.5(1),
used for real elements in V.1.3.

One can choose a map $r$ constant on each twisted Levi class and a map
$y$ such that $p=y(p)^{-1}r(p)\tau(y(p))$. One prescribed point may be
its own representative. Neither map needs to be measurable.

For **any** such maps let $Y$ be the data obtained from $X$ by
`RealJData.transportCorrections`. Both vectors at $p$ for $Y$ equal
the corresponding vectors at $r(p)$ for $X$. The following implications
quantify over all compact smooth tests and all pairs of Haar measures.

* Convergence of Arthur's sum for $X$ at all fixed points of $r$ implies
  convergence for $Y$ everywhere.
* Eventual absolute integrability of every term's density and convergence
  of the modified sum for $X$ at those fixed points imply
  `ModifiedConvergence` and `ElementLaws` for $Y$ everywhere. These laws
  give linearity, Haar scaling, twisted covariance and vanishing in the
  presence of a nontrivial character on the full centralizer.

This is a derived reduction. Transport of the neutral centralizer and
quotient measure compares the perturbations at each height, with the
inverse character factor from twisted conjugation. The transported
vectors are constant on classes as required by `ElementLawsStatement`.
The hypotheses still require the indicated convergence on representatives.
No independence from unrelated choices of rank-one tests is asserted.
