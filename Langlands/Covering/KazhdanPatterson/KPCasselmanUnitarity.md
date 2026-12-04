# Unitarizability from the covered Casselman test

`kpIsUnitarizable_of_strictMaximalJacquetSpectra` assumes the covered Casselman sufficiency statement `KPCasselmanSufficiencyStatement`. Let \(\pi\) be an irreducible admissible genuine representation of the finite cover of \(\mathrm{GL}_r\), with \(r>0\). Suppose its center acts by a unitary character and its maximal normalized Jacquet modules satisfy the strict spectral tests `HasStrictKPMaximalJacquetSpectra`. Then \(\pi\) has an invariant positive form.

By the assumed statement, \(\pi\) is square-integrable modulo the center for a left Haar measure on the central quotient. The full center is a central subgroup, and the coefficient norm used by `IsSquareIntegrableModCentralSubgroup` agrees with the one used by the assumed statement, by evaluation on coset representatives. Compact open subgroups of the cover are cofinal, so `HarishChandraSchwartz.isUnitarizable_of_irreducible_isSquareIntegrable_leftHaar` gives the invariant positive form.

The assumed statement is the sufficient direction of the square-integrability criterion for finite central extensions in Ban and Jantzen, *The Langlands quotient theorem for finite central extensions of p-adic groups*, §3.2 and Theorem 3.4, printed pp. 326–327, as formulated in `KPCasselmanSufficiencyStatement`. This file assumes that statement as a hypothesis and does not prove it.
