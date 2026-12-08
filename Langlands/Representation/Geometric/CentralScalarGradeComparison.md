# A single irreducible grade with a prescribed scalar

`ObjectRepFiltration.HasSingleScalarGrade` selects an irreducible grade on
which a group element acts by a specified scalar. It excludes irreducible
subquotients with that scalar from every other grade.

For a finite-length smooth complex representation with such a filtration,
`ObjectRepFiltration.isIrreducible_of_scalar_subquotient` proves that every
nonzero subquotient on which the element acts by the specified scalar is
irreducible. Scalar action descends through the injection and surjection
presenting an actual subquotient. Each simple factor of a subquotient with
the scalar therefore occurs in the selected grade and is isomorphic to it.
Jordan–Hölder additivity counts one copy of this grade in the original
representation. The multiplicity can only decrease on passing to a
subrepresentation and then a quotient. The subquotient thus has length one.

The finite-length argument uses actual subquotients and their
Jordan–Hölder multiplicities. It gives a scalar version of the support
selection in the Jacquet class comparison of Lapid–Mínguez,
*On parabolic induction on inner forms of the general linear group
over a non-archimedean local field*, Selecta Mathematica 22 (2016),
Appendix A, Lemma A.5, manuscript pp. 47–48.
