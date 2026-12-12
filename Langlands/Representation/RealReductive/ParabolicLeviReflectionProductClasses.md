# Counting Cartan reflection products modulo real realization

`torusCorootSubsetClass` sends a finite subset of indices to the sum of its
coroot classes in the span inside the lattice quotient by \((1-S)X_*(T)\).
When \(Sa_i=-a_i\), each coroot class is killed by two, since
\((1-S)a_i=2a_i\). Reducing the integral coefficients modulo two proves that
finite subsets exhaust the span.

`ParabolicPair.reflectionProduct_realizationClasses_card` applies to a finite
commuting family of involutions of a Cartan. It assumes that a subproduct
has a representative in the full real zero Levi exactly when its coroot
sum belongs to the difference lattice. Multiplying two subproducts cancels
the common factors and gives the product indexed by the symmetric difference.
The coroot sum for that difference vanishes in the quotient precisely when
the two subset classes agree. The quotient of subsets by this equivalence
is therefore in bijection with the coroot class span. The finite duality
calculation in `DualTorusCorootCount` identifies its cardinality with the
number of simultaneous coroot evaluations on fixed dual torus points.

This is the counting step of the real Weyl quotient calculation in
Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability
for real groups* (1983), §3.7, equations (3.7.4)–(3.7.5) and the finite
duality argument that follows them.
