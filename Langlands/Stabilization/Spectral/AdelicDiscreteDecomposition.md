# The two discrete formulas in X.5.8

`AdelicDiscreteDecompositionStatement` gives the distribution formula of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II,
X.5.8, p. 1216, and the coefficient equality (2) on p. 1217.

The first part concerns an arbitrary `AdelicEndoscopicFamily B` with inputs
as in `AdelicStableDiscrete`. It states that its sum of transferred
coefficients is semi-finite with trace `B.distribution`. On a test with
units outside $V$ the sum over data converges to its finite sum over `B.E V`.
For each contributing datum, matching tests exist at that level and the
transferred trace is the smaller stable trace on any such match. The
projection of the coefficients onto a pair $(\nu,c^V)$ is `B.atPair`.
Thus the inner sums use exactly the infinitesimal and spherical transfer
relations, even when the family is infinite across levels.

In the second part take a quasi-split inner chart with trivial character
and all proper relevant elliptic classes, as specified by `B.Exhausts true`.
The trace formula input is a semi-finite combination $d$ whose trace is the
invariant discrete distribution. In applications its label projections are
the separated discrete terms of X.5.1. The conclusion for
$b=\texttt{B.stableCoefficients}\ A\ d$ is semi-finiteness, the trace
identity with `B.stableDiscrete`, and

\[
 b_\nu(c^V)=d_\nu(c^V)-\texttt{B.atPair}\ V\ \nu\ c^V.
\]

At every test with units outside $V$ the trace sum over $c^V$ has finite
support for each $\nu$, and the resulting sum over $\nu$ converges absolutely
to the stable discrete subtraction. Here “stable” designates the inductive
formula. Stability on tests with a stably null factor is a separate part of
the proposition requiring geometric and proper Levi comparisons.
