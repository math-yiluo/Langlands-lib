# Detecting quasi-compact geometric stabilizers by a lattice

Let a commutative group scheme \(G\), locally of finite type over a finite
field \(k\), act on a \(k\)-scheme \(X\). Write \(P=G(\bar k)\) and
\(c:P\to B\) for the quotient by the geometric points of the identity
component. For \(x\in X(\bar k)\), write \(P_x\) for its stabilizer in \(P\).

`LatticeStabilizerStatement` gives two criteria for quasi-compactness of all
the scheme stabilizer fibres over \(\bar k\).

* It is equivalent to finiteness of \(c(P_x)\) for every \(x\).
* For each torsion-free subgroup \(L\subset P\) such that \(c(L)\) has finite
  index in \(B\), it is equivalent to freeness of \(L\) on \(X(\bar k)\).

The bounds may depend on the point. The subgroup need not descend to \(k\).

This is a derived criterion for applying the lattice argument in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 3.4.1,
printed p. 43, to the finite-field hypotheses of `LatticeSchemeDescentStatement`.
The forward implications come from `GeometricStabilizerStatement`. For the
converses, `NeutralPointStatement` supplies both torsion in the kernel of
\(c\) and quasi-compactness of the identity component. If \(L\) acts freely,
then \(c(P_x)\) injects into \(B/c(L)\). Via `PointComponentsStatement`,
finiteness of \(c(P_x)\) confines the closed stabilizer fibre to a finite
union of translates of the geometric identity component.
