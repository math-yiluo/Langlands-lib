# Realizing jets inside a subspace of orbital tests

In Mœglin–Waldspurger, vol. 1, I.5.2 (3), pp. 122–123, one step
in the real cuspidal germ argument is to find a cuspidal test with the
prescribed infinitesimal expansions. The following derived criterion
reduces that step to finite orders under the analytic hypotheses of
[ChamberAtlas](ChamberAtlas.md).

For a stage $P:E\to A.Q$ and a common invariant parameter $r$,
`MultiplierSubspace C P r` requires that $P^{-1}C$ be closed in $E$
and that smooth functions of $r$ preserve membership in $C$ when
multiplying all regular orbital evaluations. By `of_rows` both hold
when $C$ is defined by vanishing on a family of indices whose evaluations
are continuous on the stage. This applies in particular to a description
of cuspidality by vanishing on nonelliptic indices if these conditions
have been verified.

* `Atlas.liftWithin` multiplies all regular rows by a common weighted
  bump. The result lies in $C$ by stability, belongs to the image of
  the stage by the support bound and represents the given germ because
  the bump equals one near zero.
* `subspaceSamples` restricts the Taylor sample map to $P^{-1}C$.
  For `smallWithin` take a stage neighborhood controlling derivatives
  through order $N$. Vanishing on the samples through $N$ gives flatness
  through $N$ in every chamber. Choose a common bump radius for the
  finitely many charts. Their derivative losses are the identity, so
  `cutoffOrder_id` and `Shrinking.small` give the required derivative
  bounds. In the ball of radius $t$ each orbital row agrees with the
  smooth extension for sufficiently small $t$. Outside the ball the
  multiplier vanishes. The resulting equality holds on open regions,
  hence also for the derivatives there.
* `realizeWithin` assumes a separated, complete, first countable stage
  with uniform addition and continuous complex scalar multiplication.
  Given $x\in A.Q$, suppose for every $n$ that some $y\in C$ matches
  all homogeneous Taylor terms of $x$ through $n$ on every chart. Lift
  this $y$ to the stage while preserving its germ. The ray formula gives
  the required equality of the samples. The closed subspace $P^{-1}C$
  is complete, so [JetClosedRange](JetClosedRange.md) realizes all
  samples at once. Injectivity of the atlas coefficients then gives a
  single element of $C$ with the same localization as $x$.

The construction leaves finite-order matching and the geometric
hypotheses of the atlas to be verified in an application.
