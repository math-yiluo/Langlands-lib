# Evaluation by a smooth compact test on a finite-dimensional function space

Fix an open set \(\Omega\) in a finite-dimensional real normed space, a
measure finite on compacts and positive on nonempty open sets, and a
finite-dimensional complex space \(V\) of functions continuous on \(\Omega\).
For each \(x\in\Omega\), `finiteDimensionalTestEvaluation` gives a smooth
function \(\psi\) compactly supported in \(\Omega\) with
\[
f(x)=\int \psi(y)f(y)\,d\mu(y)\qquad(f\in V).
\]
The same test works for every \(f\in V\).

The proof uses separation by smooth tests. If the integral vanishes for
every test, then \(f\) vanishes almost everywhere on \(\Omega\), and
continuity and positivity of the measure on open sets give \(f(x)=0\).
Finite-dimensional duality places evaluation at \(x\) in the span of the test
pairings. The pairings already form a linear subspace, which gives a single
test for the evaluation.
