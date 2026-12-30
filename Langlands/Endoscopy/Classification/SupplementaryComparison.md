# The supplementary slice of the global spectral sum

`SupplementaryFamily.Selected` is the subtype of spectral indices carrying the chosen supplementary label. `retain` restricts the weights, distinguished labels and other auxiliary labels to that subtype. Two different indices remain separate even if all their labels and weights agree.

The calculation models the specialization from (7.4.12) to (7.4.13) in Arthur, *The Endoscopic Classification of Representations*, §7.4, pp. 421–422. `extract` starts with an identity of finite sums for every supplementary test. It applies `SupplementaryFamily.selector` to the equality of functions. On the component side this replaces the supplementary packet product by the selected character at the shifted component. On the spectral side the terms with any other supplementary label vanish. The spectral sum is therefore over `Selected`, with original weights.

`AuxiliaryLocalization.select` applies this calculation to a comparison varying all three groups of tests. It takes a term $T_y(f,t)$, its factorization into provisional and auxiliary values at the localization of $s+y$, and an identification of the chosen character with the prescribed supplementary coefficient. `AuxiliaryLocalization.comparison` then yields the local `AuxiliaryComparison`. Only the selected fibre must satisfy `SpectralRows.Admissible`. This allows freeness in the order-two case to depend on the chosen tuple as in Arthur, Lemma 7.4.2, pp. 422–423.

The result is conditional on the comparison before selection, the full local component convention, the indicated factorization and prescription, and the divisibility data. It does not derive freeness of any particular outer action or assert a comparison beyond the tests in the hypotheses.
