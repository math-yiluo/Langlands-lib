# Finiteness and isolation along the regular weights

`HasKPRegularWeightComparison` is the weighted identity after the common scalar factor in the regular test formulas has been cancelled. Its weights are strictly decreasing integral tuples with last coordinate zero as in Flicker–Kazhdan, *Metaplectic correspondence* (1986), §15. The index `none` gives the source, with the remaining indices on the spectral side. Each term uses a multiset of nonzero exponent tuples and its own pullback degree. The comparison includes convergence of each sum.

## Finiteness

`HasKPRegularWeightComparison.finite` takes natural number coefficients and a uniform positive bound on the cardinalities of the exponent multisets. It proves that only finitely many indices have both a nonzero coefficient and a nonempty multiset. The proof restricts to the positive multiples of the weight $(r,r-1,\ldots,0)$. At the $k$th multiple the evaluations are $k$th powers because each exponent is a character. Enumerate the evaluations at the first weight and pad the resulting tuples with zeros to the common length. This preserves all positive power sums. Since the original evaluations are nonzero, a nonempty multiset gives a nonzero tuple. The claim follows from `HasKPIntegralPowerTraces.finite`.

## Spherical isolation

`HasKPRegularWeightComparison.spherical_of_integral` takes two comparisons with the same exponent data. One has arbitrary complex coefficients and the other has nonnegative integral coefficients nonzero wherever the first coefficients are nonzero. Assume positive degrees, a spherical source, Weyl Jacquet support, and a common product of the powered inducing coordinates on the contributing terms of the complex comparison.

The Weyl multiset gives a uniform cardinality bound, so the first lemma applies to the integral comparison. Set the complex coefficients of terms with empty exponent multisets to zero. This preserves the regular identity and all spherical coefficients, since the spherical multiset is the full Weyl multiset. The resulting coefficients have finite support. Now `hasSum_kpRegular_sourceSpectrum` gives the source coefficient as the sum of the complex coefficients on the spherical terms with the source's powered parameter.

This is a way to obtain the finiteness needed for the isolation step in §§19–20, pp. 84–86, using two convergent comparisons. It makes no claim that the requisite local trace expansions or global identities hold for a given family.
