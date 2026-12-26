# Calibrating the stabilizer measures on one test

`OrbitCalibrationStatement` is a criterion for `OrbitTransport`, as used by
`RefinesRow`, `RowTransport` and the principal adjoint comparison. It applies
to two measured `OrbitTerm`s $A,B$ for a continuous action of a locally compact
second countable group $G$ on a Hausdorff space $Y$. Use the same two-sided
Haar measure $\mu$ on the group. Let $c$ be a continuous group automorphism
with continuous inverse preserving $\mu$, and let $h\in G$. An injection
$E:Y\to Y$ is assumed to satisfy

$$E(j\cdot A.x)=c(j)\cdot E(A.x),\qquad E(A.x)=h^{-1}\cdot B.x.$$

There exists a positive real $d$ such that for all Schwartz–Bruhat tests
$f,g$ with $f(y)=g(E(y))$ on the orbit of $A.x$,

$$A.\mathrm{integral}(f)=d\,B.\mathrm{integral}(g).$$

These are the unweighted integrals. If the second integral is nonzero, equality
of the two integrals is equivalent to `OrbitTransport A B c h`. In particular,
one such comparison suffices to establish exact transport of the stabilizer
Haar measures compatible with the given quotient measures. For refinement of
rows on the same space one can take $c$ and $E$ to be identities.

The criterion comes from Haar uniqueness on the stabilizer and scaling of
compatible quotient measures. It leaves the choice of a test with nonzero
integral and the calculation of that integral to each application.
