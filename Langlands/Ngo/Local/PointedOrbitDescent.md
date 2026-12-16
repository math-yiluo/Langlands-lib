# Descent from a pointed orbit

Let \(C\) be a commutative algebra of dimension \(|W|\) over a field
\(F\), with \(W\) a finite group acting on functions by \(\rho\). Let
\(x:C\to L\) be an algebra map into a finite Galois extension of \(F\).
Assume the \(x\circ\rho(w)\) are pairwise distinct. The homomorphism
`orbitEvaluation` sends \(a\) to the tuple \(w\mapsto x(\rho(w)a)\).

In `PointedOrbitDescentStatement` the group \(I\) maps onto
\(\operatorname{Gal}(L/F)\) by \(\theta\), and its homomorphism
\(\pi:I\to W\) satisfies \(\theta(i)x=x\circ\rho(\pi(i))\).
Evaluation is injective. A tuple \(p\) has a unique preimage precisely when
\[
  \theta(i)(p(w))=p(\pi(i)w)
\]
for every \(i,w\). Moreover, for any commutative base ring \(R\) with
compatible algebra structures through \(F\), an element of \(C\) is integral
over \(R\) exactly when all its evaluations are integral over \(R\).

This is an algebraic step in the calculation of geometric components in
Ngô §3.9. A choice of point on a split generic cameral cover numbers its
points by \(W\). Interpolation identifies the scalar extension of its
algebra with the algebra of tuples. Galois descent then gives the displayed
condition, with multiplication on the left because \(\rho\) acts on
functions. The integrality test comes from multiplying monic annihilators
of the separate evaluations. It allows the same coordinates to be used
for the integral closure.
