# A proper quotient by a lattice over a finite field

`LatticeSchemeDescentStatement` starts with the scheme reduction \(X\)
of an ind-projective presentation over a finite field \(k\). A commutative
group scheme \(G\) locally of finite type acts on \(X\), with quasi-compact
stabilizers at the points over the specified algebraic closure.
`Counting.DiscreteSubgroup` gives an étale subgroup \(D\) with torsion-free
geometric points. Its geometric points may carry a nontrivial Galois action.

Suppose that, for an extension \(K/k\), an étale surjection \(X_K\to Y\)
to a quasi-compact separated scheme has the extended action and second
projection as its kernel pair. Then the fppf sheaf quotient of \(X\) by
\(D\) is represented by a reduced proper \(k\)-scheme \(Q\) in which
every finite set of points has an affine open neighborhood. The quotient
map is étale and surjective. Some reduced projective closed subscheme
\(Z\hookrightarrow X\) maps finitely and surjectively to \(Q\).

This is a derived finite-field step for the truncations of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §3.4, Proposition 3.4.1 (p. 43).
`LatticeOrbitStatement` supplies freeness and `LatticeStageDescentStatement`
provides the projective family of representatives. This allows finite
surjective descent of the affine neighborhood property from the family
to the quotient algebraic space. The conclusion gives the scheme and
`IsOrbitQuotient` hypotheses used for the space in `Counting.LatticeTraceStatement`.
The existence of the reduction, the stabilizer bound, and the quotient
over the extension are inputs. Projectivity of \(Q\) is outside this statement.
