# Topological coordinates on regular stable Lie classes

Let \(F\) be a nonarchimedean local field of characteristic zero with
algebraic closure \(K\). Consider the isometry schemes \(G\) of the
split symplectic and odd orthogonal forms `SplitBC.gram` and of
`EvenOrthogonal.gram m d` for \(d\in F^\times\). In both orthogonal cases
impose determinant one. Write \(H\) for the corresponding matrix group
and \(Z\) for the space of skew-adjoint matrices. The invariant \(\chi\)
consists of the traces of the first \(n\) positive even powers in the
split families of rank \(n\). In the even orthogonal family
`EvenOrthogonal.evenInvariant` uses \(m\) such traces and the signed
Pfaffian sum of the Gram matrix times the Lie matrix.

`Langlands.Endoscopy.Tempered.ClassicalCoordinatesStatement` asserts
that these schemes are affine and locally of finite type and that the
defining inclusion and its differential give topological isomorphisms
\[
 b:G(F)\longrightarrow H,\qquad L:\mathfrak g(F)\longrightarrow Z
\]
of groups and of \(F\)-vector spaces respectively. They satisfy
\(L(g\cdot y)=b(g)\cdot L(y)\). For \(x\) with toral centralizer, the
preimage under \(L\) of the fiber of \(\chi(Lx)\) consists exactly of
the rational Lie vectors conjugate to \(x\) over \(K\).

Suppose \(X_j\), \(j\in\operatorname{Fin}(s)\), represent the distinct
rational orbits of that stable class exhaustively, and each \(X_j\) has
toral centralizer. Then \(s>0\), all \(L(X_j)\) lie in the fiber, and
each satisfies a separable polynomial over \(F\). For every \(z\) in
the fiber there is a unique index \(j\) for which some \(h\in H\) gives
\(h^{-1}\cdot L(X_j)=z\). The conjugating element can vary.

This is a derived comparison for using matrix orbital integrals in the
character expansion of AGIKMS, Appendix D.4, pp. 188–189. It combines the
algebraic stable class comparison with rational point topologies and the
transport of a given family of orbit representatives.
