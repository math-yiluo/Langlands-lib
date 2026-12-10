# Globalization of the singular translation image

`HasIrreducibleUnitarizableTranslation` requires the full generalized central eigenspace of the tensor product to be an irreducible Harish-Chandra module with a positive invariant Hermitian form. Under this hypothesis, `exists_unitaryHilbertTensoringImage_of_translation` applies tensor-product admissibility and restricts it to the eigenspace. The unitary globalization of that eigenspace is irreducible, and its Harish-Chandra module maps onto the entire eigenspace via an injective intertwiner.

`exists_unitaryLimitOfDiscreteSeries_of_two_rho` applies this construction to a regular discrete-series seed of parameter \(\lambda+2\rho\) and a finite-dimensional irreducible representation with a lowest-weight vector of weight \(-2\rho\). The compact Cartan and connectedness give \(G={}^{0}G\), so the seed is unitary on \(G\). Unitary admissibility passes to its Harish-Chandra module by the inclusion of the \(K\)-finite vectors. Analytical integrality and dominance of \(2\rho\), together with the given infinitesimal character at \(\lambda\), supply the remaining data of `IsLimitOfDiscreteSeries`.

The construction implements the tensoring step in Knapp, *Representation Theory of Semisimple Groups* (1986), §XII.7, with its irreducibility and unitarizability hypotheses expressed on the algebraic image before globalization.
