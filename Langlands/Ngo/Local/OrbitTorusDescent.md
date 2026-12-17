# A torus on a pointed cover

Let a finite group \(W\) act on a commutative \(F\)-algebra \(C\) by
\(\rho\) and on an abelian group \(X\) by \(\tau\). The group `orbitTorus`
consists of homomorphisms \(q:X\to C^\times\) satisfying
\(q(\tau(w)m)=\rho(w)q(m)\). For a character lattice these are the
equivariant points of a split torus over the cover. We allow arbitrary
abelian groups in the statement. Evaluation at \(x:C\to L\) gives
`orbitPointEval`.

The assumptions in `OrbitTorusDescentStatement` are those of
`PointedOrbitDescentStatement`. The algebra has dimension \(|W|\) over the
field \(F\), the orbit of \(x\) consists of distinct points over the finite
Galois extension \(L/F\), and the group \(I\) acts via a surjection
\(\theta:I\to\operatorname{Gal}(L/F)\) and a homomorphism \(\pi:I\to W\)
with \(\theta(i)x=x\circ\rho(\pi(i))\).

Evaluation is injective and its image consists of the homomorphisms
\(p:X\to L^\times\) such that
\[
   p(\tau(\pi(i))m)=\theta(i)(p(m)).
\]
For any compatible commutative base ring \(R\), `integralOrbitAction`
restricts \(\rho\) to the integral closure of \(R\) in \(C\). Evaluation
`integralOrbitPointEval` on the corresponding group is injective with image
given by the same condition together with integrality over \(R\) of every
\(p(m)\). This tests inverse values as well by taking \(-m\).

This is an application of pointed orbit descent to the character groups in
Ngô §3.9. It compares equivariant points on a generic cameral cover and on
its normalization in the same coordinates on a chosen branch.
