# Haar and generator normalizations for the similitude trace formulas

`similitudeTraceNormalization_of_scalarRestriction` uses the scalar restriction
hypotheses to identify the positive rational quotient with the norm-one rational
quotient. Compactness and rational discreteness imply right invariance of Haar
on the norm-one group.

For a connected reductive group, a nonzero character restricts nontrivially to
some central split torus. An exponent coordinate on that torus supplies a real
one-parameter family on which the adelic character logarithm is surjective.
If the character restricts to zero on the scalar torus, its logarithm descends
to the positive rational quotient by the product formula. Compactness rules out
that surjectivity. The real signature and finite Weil restriction give
connected reductivity for the two similitude groups.

The scalar torus remains central under the diagonal map into the restriction of
scalars. On an affine test algebra, its image is the coefficient extension of
the scalar point. This gives commutation on the universal affine test and
therefore on all tests. The central split torus has finite-index character
restriction, and its image is fixed by coefficient conjugation.

`similitudeTwistNormalization_of_traceNormalization` applies the positive
quotient comparison to the generator and its finite order. The comparison
supplies preservation of the subgroup and invariance of the actual quotient
measure under the inverse automorphism. The theorem `similitudeTraceNormalizations`
combines these results with `similitudeDiagonalHaarComparison`. This identifies
the measures on both scalar factors with explicit positive multiples of \(dr/r\)
and gives the pushforward under the \(l\)-th power map. These normalizations are
for the ordinary and twisted comparison in Labesse, *Fonctions élémentaires et
lemme fondamental pour le changement de base stable*, §6, pp. 528–529.
