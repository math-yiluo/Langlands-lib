# Common marks for Picard frames

Let \(X\) be a smooth integral curve over an algebraically closed field
\(k\), with Noetherian underlying space. Evaluate the family on \(k\)
itself. Suppose a parameter \(a\) lands in the regular open on a nonempty
open of this curve. Assume a `RegularTorusChart` for the commutative
centralizer \(J\). Assume its character group \(M\) is finite free
over \(\mathbb Z\) and that both the map over the regular open and the
auxiliary cover are surjective.

`exists_picard_marks` enlarges any finite set of closed marks so that
on the complement the parameter is regular and every torsor in a given
finite family of \(a^*J\)-torsors has a section. This holds for every
further enlargement by finitely many closed points.

The construction comes from the need to describe several Picard classes
using one collection of formal discs. The projection from the family
evaluated at \(k\) to \(X\) is an isomorphism. The generic point belongs
to the inverse image of the regular open. So does the image of the
spectrum of its stalk, by stability under generalization.
`RegularTorusChart.isTorusAt` and comparison of the two pullbacks give
the torus hypothesis of `genericFrame`. The resulting `picardGenericFrame`
extends to a dense open by local finite presentation of the torsor.

Intersect the finitely many domains with the regular locus. This open
still contains the generic point. The proof of `exists_marks_inside`
transports the open to \(X\), where dimension one and Noetherianity
give a finite complement of closed points. Adjoin these to the original
marks. For any further enlargement `spreadAt` restricts each extended
section by lifting through its open immersion. `spreadAt_generic`
checks that composition with a lift of the generic point recovers the
prescribed generic section.
