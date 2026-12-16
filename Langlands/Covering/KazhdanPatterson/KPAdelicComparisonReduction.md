# From normalized comparisons on an adelic cover to local existence

`kpAdelicComparisonReduction` proves `KPAdelicComparisonReductionStatement`. It suffices for the local existence assertion `KPSquareIntegrableLiftExistenceStatement` to have `KPAdelicPairedComparisonsStatement`. This is a reduction combining the extension of local cover data with the product argument in `KPTracePlaceTwist` and the local transport argument in `KPCompletionStarReduction`.

## Comparison hypothesis

Fix a totally complex number field containing a primitive $n$th root of unity, a finite place $v$, degree $n>1$, rank $r+1>1$, determinant parameter $c$ and `KPTraceCoverData` $C$. A `Component` chooses local splitting data, a smooth irreducible square-integrable linear representation and its scalar character trivial on the $n$th roots of unity. `tracePlace` uses the kernel map and faithful coefficient character induced by $C$, with the inverse of the arithmetic Hilbert pairing.

For a component at $v$, `Paired` asks for a finite indexed family of auxiliary components at finite places of this same cover. It requires two `KPTracePlace.Comparison` identities, on the auxiliary family alone and on the family enlarged by the given component. The auxiliary family may be empty. The two covering spectra are separately indexed, with repetitions allowed. For all test pairs matching after central averaging for every smooth character, the sum of products of genuine covering traces must converge to the product of linear traces with each linear factor multiplied by

$$ |n|_w^{r+1} \,\mathrm{kpCharacterLiftConstant}(K_w,r+1,n,c)^{-1}. $$

Here the measures are those chosen by `KPTracePlace`. The genuine terms are irreducible and admissible with unitary central characters, which may vary among terms.

`Realizes` requires this for a component with the prescribed splitting and with representation equivalent to a smooth determinant twist of the input irreducible square-integrable representation. The given unitary scalar character and the twisting character must both be trivial on the $n$th roots of unity. `KPAdelicPairedComparisonsStatement` requires `Realizes` for all the above data. This hypothesis concerns trace identities. It includes no assertion that the auxiliary tuples occur in an automorphic representation.

## Proof

`starProducts` uses `KPTracePlace.unrestrictedComparison` to deduce the two star trace expansions at the distinguished component. The witness in `Realizes` therefore gives the expansions for a model of a twist, for the two local characters coming from $C$.

The lemma `productsAtPairing` works over an abstract local field. If every permitted Steinberg kernel map and faithful coefficient character are realized simultaneously in a family of data, the expansions for the family apply to each such pair by substitution. At a finite completion `kpTraceCoverDataExistence` gives exactly this simultaneous realization. `completionProducts` thus establishes the required `KPStarProductsAtPairing`. Identifying the place pairing by inverting it and using the arithmetic definition gives the convention of `KPCompletionStarProductsStatement`. Applying `kpCompletionStarReduction` concludes the implication. The two normalized spectral identities are assumptions of this argument.
