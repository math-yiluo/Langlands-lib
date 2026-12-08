# Inversion product denominators for real and complex general linear groups

`inversionDenominator` proves `InversionDenominatorStatement`. Over \(\mathbb R\) and \(\mathbb C\), take irreducible admissible blocks and a permutation of the blocks. The normalized intertwining operator then has a normalized presentation over the fixed compact picture. Its denominator is a product, over the inversions of the permutation, of nonzero entire one-variable functions of the corresponding parameter differences.

The proof applies `inversionDenominator_of_distributionQuotient` from `InversionDenominatorTransfer`. That theorem proves `InversionDenominatorReduction`, which derives the statement from `PrincipalSeriesDistributionQuotient`. The hypothesis is the conjunction of two Library results from `BlockPrincipalSeriesQuotient`:

- `principalSeriesDistributionQuotientFor_real` proves the distributional-quotient property for irreducible admissible blocks of \(\mathrm{GL}_n(\mathbb R)\);
- `principalSeriesDistributionQuotientFor_complex_of_banachExtension` derives the same property over \(\mathbb C\) from `ComplexPrincipalSeriesBanachExtensionStatement`. Its universe `0` instance is proved by `complexPrincipalSeriesBanachExtension`.

The statement is derived: it combines the distributional realization of irreducible admissible representations as quotients of principal series with the inversion combinatorics of the standard normalization of Mœglin–Waldspurger, §I.1, p. 607 ([Mœglin–Waldspurger 1989](https://www.numdam.org/articles/10.24033/asens.1595/)).
