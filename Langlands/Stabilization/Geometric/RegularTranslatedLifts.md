# Translated coherent lifts and regular normalization

The regular orbital normalization used for the stable products of Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–41, (3.12)–(3.12′), must respect the central translations in `DistributionBasis.CommonRatio`. This module constructs a normalization from individual orbital realizations without starting from an existing regular normalization.

Suppose every orbital label occurring in a regular stable sum admits an integral realization with nonzero ratio, the stable kernel is the intersection of the regular stable kernels, and a Haar family provides the required local quotient measures (`RegularImages`). The theorem `normalization_of_translates` allows either of two further hypotheses.

* Every regular stable class has only one rational orbit modulo the given central torus.
* Centralizer images are invariant under all ambient central translations (`CentralImages`), and the measured sums satisfy the single-class comparison `MatchesBasis`.

Under these hypotheses the resulting normalization uses product Haar measures and has any prescribed common offset for each class. `CentralImages` concerns the full centre of a local component and is stronger than the central covariance built into a Haar family.

`translated_measure` transports the quotient measure by equality of the centralizers of $x$ and $kx$. On representatives, the orbital function at $kx$ is exactly the function in the translated integral. For the second case, `CentralImages.translate` shows that the same measure is still normalized. Indeed, a central element of the height subgroup commutes with every ambient element because the latter can be corrected into the subgroup by multiplication by a central element. Testing one coordinate at a time gives the local centrality needed for the image condition.

`commonRatio_of_translates` reindexes all the translated lifts by the specified bijection of rational orbits. For a singleton, the one individual ratio works immediately. Otherwise the comparison for the destination class transfers to these normalized lifts, giving a common ratio by `regularKernelAt_iff`. Transporting back gives precisely the required translated identity. Finally `normalization_of_translates` chooses the original coherent lifts, obtains integrability from the individual orbital realizations, and cancels the nonzero scalar of each sum to identify the stably null space.
