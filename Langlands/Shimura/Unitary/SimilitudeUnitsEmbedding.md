# Similitudes as a closed subgroup of the algebra units

Module `Langlands.Shimura.Unitary.SimilitudeUnitsEmbedding`.

For a finite basis of a nonzero algebra \(A\) over a field \(k\), the map
`AlgebraInvolution.SchemeModel.toAlgebraUnits` is the group-scheme
morphism induced by `AlgebraInvolution.underlyingUnit`. On a coefficient
algebra it sends \((g,c)\) to \(g\). Its coordinate algebra map classifies
the unit in the universal similitude using the representing algebra of
`FiniteAlgebraUnits`.

The proof of `toAlgebraUnits_isClosedImmersion` shows that this coordinate
map is surjective. Specializing the universal algebra unit yields the
universal similitude unit. Specialization also preserves inversion,
so both sets of unit coordinates are in the image. Choose a basis
coordinate \(i\) for which the coefficient of \(1_A\) is nonzero.
The \(i\)-th coordinate of \(g\,\sigma(g)\), divided by that coefficient,
specializes to \(c\). Applying the same calculation to \(g^{-1}\)
gives \(c^{-1}\). The coordinates of the unit and its inverse, the
multiplier and its inverse generate the similitude coordinate ring.
Surjectivity therefore gives the closed immersion.

This realizes the algebraic subgroup inclusion used in the compactness
argument for Clozel's similitude extension (1991, Lemma 5.6).
