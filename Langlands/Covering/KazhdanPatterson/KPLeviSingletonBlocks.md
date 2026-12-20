# Singleton blocks in the proper Levi parameter criterion

`LeviSummand.HasHigherBlockCoefficients` asks for a nonzero vector with
finite cyclic coefficients separately for each determinant-power block of
size greater than one. Under Mezo's first assumption,
`LeviSummand.separate_of_higher` extends this to every block of the genuine
irreducible summand.

For a block of size one every projected element is scalar, as witnessed by
its determinant. Thus `blockScalar_commute_power` shows that the image of
the determinant-power subgroup is abelian. By `powerBlockFactor` the
image and its centralizer generate the covered Levi, so the image is
central. The unitary Schur lemma gives scalar action by a function $\chi$.
With the inner product linear on the right, the coefficients in
`HasFiniteCyclicCoefficients` all lie in the span of $\overline{\chi}$.
This works for every nonzero vector.

In `KPLeviParameter.of_minimalParabolic` the positive block sizes sum to
the ambient rank, and the number of blocks is at least the rank and greater
than one. Hence all blocks have size one. This includes every proper shape
in rank two. The theorem applies `KPLeviParameter.of_separateCoefficients`
with the resulting automatic bounds. It retains the hypotheses on Mezo's
first assumption, compactness of the additive adele quotient, comparison
of completions and the localized inductions of the specified summand.
