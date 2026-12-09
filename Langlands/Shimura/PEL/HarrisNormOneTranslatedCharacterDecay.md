# Translated tempered character pairings on the Harris norm-one group

Let \(D\) be a Harris datum with signature charts \(C\) in dimension \(r+2\), and let \(a_t\) be the positive boost in the distinguished factor, pulled back to the multiplier-one subgroup by the reindexed unitary chart. Let \(\mu\) be a Haar measure on the norm-one group. Suppose \(P\) is tempered for \(\mu\), has central character \(\chi^{-1}\), and has regular character function \(\Theta\) for the normalization using \(\mu\) and \(\chi\).

For each \(0<s<r+1\) and each smooth compactly supported test \(f\) on the norm-one group, `harrisNormOneTranslatedCharacterDecay` gives a constant \(B\geq 0\) such that, for every \(t\geq 0\), \(x\mapsto f(x)\Theta(a_t x)\) is integrable and
\[
\left|\int f(x)\Theta(a_t x)\,d\mu(x)\right|
\le B e^{-st}.
\]

`harrisNormOneCharacterEigendistribution` realizes the regular character on these tests as the trace of the integrated action of a Hilbert representation. The compact-finite vectors form a dense subspace, and their diagonal coefficients retain their tempered \(L^p\) integrability on the multiplier-one subgroup. The proof transports this integrability and the restricted Haar measure through the unitary chart. `harrisBallTemperedSandwichDecay` gives the operator bound in that chart, and `openSubgroupSandwichBound` extends it to the full norm-one group using the index bound. The closed linear realization of the norm-one group permits the use of `translatedTraceBound`. The character identity on a left-translated test and the left invariance of \(\mu\) then give both claims.
