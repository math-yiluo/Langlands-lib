# Exceptional support after inversion

In Mœglin–Waldspurger, vol. 2, X.3.5, pp. 1164–1166, the first reduction
by inversion leaves a restriction at the exceptional elements. Here is a
support formulation for nonarchimedean local fields of characteristic zero.
It also gives a consequence for singular geometric inputs on the domain of
the epsilon map, using VIII.4.4, pp. 974–978.

Let $M$ be the source Levi of the weighted comparison `C` in $G$. Let $R$
and $Q$ be continuous invariant parameters on the twisted spaces of $M$
and $G$ respectively, with zero-dimensional Hausdorff parameter spaces.
Use the restrictions $r,q$ to the corresponding strongly regular points.
Write $X$ for the exceptional set in the ambient parameter space and put
$$
 D_\delta=I_M^{G,E}(\delta,\cdot)-I_M^G(\delta,\omega,\cdot).
$$
The two integrals are `C.E.integral C.stable` and `C.invariant.integral` in
the Haar coordinates of the comparison. `ExceptionalSupport` requires
$D_\delta$ to vanish on every raw test vanishing on $Q^{-1}(X)$, for every
$\delta$ with finite rational orbit support on $M$. The condition uses the
original tests, before passing to orbital classes.

`SupportStatement` combines the following claims.

* `OrbitSupport` takes a distribution with finite rational orbit support
  into the sum of local duals at parameters of $R$. It uses the two
  descriptions of geometric support of vol. 1, I.5.1, pp. 119–120.
* `SupportCriterion` uses the evaluation input `EvaluationStatement` of
  VIII.4.4, the `Realizes` property for the epsilon class of the given
  integrals, and `Weighted.SourceStabilityLaws` for regular evaluations
  and measure lines. On each test in `tests00` agreement at all ambient
  strongly regular points of the Levi is equivalent to agreement at every
  geometric distribution. For finite $X$, agreement on all these tests
  is equivalent to `ExceptionalSupport`.
* Given `Multiplies` of X.3.5 (1), the last equivalence for finite $X$
  also characterizes support by vanishing of the transferred constant
  terms on the rows with nonzero multiplier. For arbitrary $X$ the zero
  multiplier family implies `ExceptionalSupport`. If $X$ is empty, it
  implies `EndoscopicWeightedIdentity`, the comparison II.1.16(i),
  vol. 1, p. 259, including the dual Haar line on $M$ and the test measure
  line on $G$.

These conclusions concern the specified parameter maps and the comparison
realized by VIII.4.4. When $X$ is nonempty, proving that a distribution
supported there is zero on all tests still requires an additional argument.
