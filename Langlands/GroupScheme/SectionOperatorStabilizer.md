# The section operator on the open of comparison

This is the stabilizer identification used with Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Lemma 2.1.1 and §3.3, printed p. 42. It works
for a scheme action \(b\) of \(G\) on \(Z\), a map \(\chi:Z\to C\)
and a map \(\varepsilon:C\to Z\). Write \(I\) for the universal stabilizer
and \(J=\varepsilon^*I\). Suppose \(f:\chi^*J\to I\) satisfies
`IsSectionExtension` on the open \(U\) of \(Z\).

Fix a parameter \(c:T\to C\), a test scheme \(V\) over \(T\), and a point
\(x:V\to Z\) mapping into \(U\) with invariant the restriction of \(c\).
`IsSectionExtension.sectionOperatorEquiv` identifies the \(V\)-points of
\(c^*J\) with the elements of \(G(V)\) that fix \(x\).
`sectionOperatorEquiv_apply` identifies the underlying element of \(G(V)\)
with `sectionOperator` under the usual equivalence of base change points.

The proof uses the following identifications.

* The equality of invariants identifies the two test schemes over \(C\).
  Applying base change adjunction twice gives the points of \(\chi^*J\)
  lying over \(x\).
* The restriction of \(f\) to \(U\) is a composite of isomorphisms.
  Lifting \(x\) to \(U\) and applying adjunction shows that composition
  with \(f\) is bijective on these points.
* `stabilizerPointsEquiv` uses the group projection of the stabilizer
  and the map `stabLift` in the reverse direction. Equality of both
  projections proves the inverse identity on stabilizer points.

The compatibility with the section operator follows by comparing the two
projections of the point in the pullback defining \(\chi^*J\).
