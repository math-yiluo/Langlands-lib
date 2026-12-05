# Local triviality and fibre cohomology of elementary fibrations on complex points

This file states two classical facts about an elementary fibration over \(\mathbf C\) and
does not prove them. Throughout, schemes over \(\mathbf C\) are objects of
`Over (Spec ℂ)`, `complexPoints` (module
`Langlands.Cohomology.ArtinComparison.ComplexEtaleSite`) is the space of complex points
with its classical topology, and `HasRelativeCurveCompactification` (module
`Langlands.Cohomology.ArtinComparison.ElementaryFibration`) gives, for a morphism
\(f : X \to S\), an open immersion \(j : X \to P\) and a closed immersion \(i : D \to P\)
with complementary images, where \(p : P \to S\) is proper and smooth of relative
dimension one with geometrically irreducible fibres, \(p \circ j = f\), and
\(D \to S\) is finite, étale and surjective.

## Statements

`ElementaryFibrationLocalTrivialityStatement`: let \(S\) and \(X\) be locally of finite
type over \(\mathbf C\), with \(S\) smooth, and let \(f : X \to S\) be a morphism over
\(\mathbf C\) with `HasRelativeCurveCompactification f.left`. Then every point
\(s \in S(\mathbf C)\) has an open neighbourhood \(V\) such that, for some topological
space \(F\), the restriction \(f(\mathbf C)^{-1}(V) \to V\) of \(f(\mathbf C)\) is
homeomorphic over \(V\) to the projection \(V \times F \to V\) (Mathlib's
`IsHomeomorphicTrivialFiberBundle`, applied to `Set.restrictPreimage`).

`PuncturedCurveCohomologyStatement`: let \(Y\) be locally of finite type over
\(\mathbf C\) with `HasRelativeCurveCompactification Y.hom`, so that \(Y\) is the
complement of a nonempty finite étale closed subscheme \(D\) in a smooth proper
geometrically irreducible curve \(P\) over \(\mathbf C\). Let \(R\) be a commutative ring,
\(M\) an \(R\)-module with finite underlying set and \(C\) the constant sheaf \(M\) on
\(Y(\mathbf C)\) (Mathlib's `constantSheaf` for the open-set Grothendieck topology). Then
the ordinary cohomology \(H^q(Y(\mathbf C), C)\)
(`TopologicalDerivedSections.ordinaryCohomology`, the right derived functors of global
sections on module sheaves) vanishes for \(q \ge 2\) and has finite underlying set for
\(q = 0\) and \(q = 1\).

## Sources

Both statements are the two facts used in Variante 4.6 of SGA 4, Tome 3, Exposé XI
(printed p. 77, PDF p. 80 of `sga4-1973-tome3-deligne-xvii-original-scan`). For an
elementary fibration \(X \to S\), it notes that \(X(\mathbf C) \to S(\mathbf C)\) is a
locally trivial fibre space whose fibres are isomorphic to \(X_o(\mathbf C)\), for
\(X_o\) a fibre of \(X/S\). It also notes that \(X_o\) is a smooth connected non-complete
curve, so that \(\pi_n(X_o(\mathbf C)) = 0\) for \(n > 1\) and \(\pi_1(X_o(\mathbf C))\)
is free (of finite type). The local triviality follows from the Ehresmann fibration theorem
for the proper submersion \(P(\mathbf C) \to S(\mathbf C)\) together with the finite
covering \(D(\mathbf C) \to S(\mathbf C)\), which is why the base is assumed smooth.

A fibre \(X_o\) of an elementary fibration over a complex point has a relative curve
compactification over \(\mathbf C\) by base change
(`HasRelativeCurveCompactification.baseChange`), and
`PuncturedCurveCohomologyStatement` is the cohomological form of the facts quoted for
\(X_o\). Classically, the complex points of a smooth connected complex curve of genus
\(g\) with \(r \ge 1\) points removed have the homotopy type of a wedge of
\(2g + r - 1\) circles, so their cohomology with coefficients in \(M\) is \(M\) in
degree \(0\), \(M^{2g + r - 1}\) in degree \(1\) and zero above. The proof of
Lemme 4.5 in the same Exposé (printed pp. 75–76, PDF pp. 78–79) uses that the fibres of
an elementary fibration have cohomology only in degrees \(0\) and \(1\) to show that the
higher direct images of \(\mathbf Z/n\) along \(X(\mathbf C) \to S(\mathbf C)\) vanish
above degree one and are locally constant in degrees zero and one. There the
coefficients are \(\mathbf Z/n\); here \(M\) is any finite module over any commutative
ring, and the argument is the same.
