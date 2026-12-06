# Scalar extension for section cohomology over finitely many orbits

Let \(G\) act on \(S\) and let \(A\) be a \(K\)-linear representation of
\(G\). For a field extension \(K\to L\),
`Langlands.Cohomology.OrbitLinearTransport.sectionsScalarUnit` takes a
section \(f\colon S\to A\) to the section \(s\mapsto 1\otimes f(s)\)
of the extended coefficient representation. The action on sections
pulls back the argument and acts on the value. The pointwise unit
intertwines this action. `sectionsScalarComparison` is the resulting
\(L\)-linear comparison from the scalar extension of the cohomology
of \(K\)-linear coefficients to the cohomology with extended
coefficients.

Suppose \(S\) has a finite family \(a_j\) meeting each \(G\)-orbit once.
`sectionsScalarComparison_bijective` proves that the comparison is
bijective if the canonical scalar comparison with coefficients \(A\)
is bijective on \(H^q(G_{a_j},A)\) for every \(j\). To see this,
restrict cochains to each stabilizer and evaluate their values at
\(a_j\). This evaluation commutes with the pointwise unit by
`groupCohomologyScalarComparison_map`. The orbitwise evaluation
isomorphism identifies both cohomology groups with finite products of
stabilizer cohomology groups. Since tensor product commutes with finite
products, the comparison identifies with the product of the
stabilizer comparisons. The argument allows \(S\) to be infinite.

`finite_sectionsCohomology` uses the same orbitwise isomorphism to
deduce finite-dimensionality from finite-dimensional cohomology at
every stabilizer.
