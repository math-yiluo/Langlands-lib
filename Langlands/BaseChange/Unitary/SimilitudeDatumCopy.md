# Copies of cyclic similitude data

`ModelCopy.datum` takes an `UnramifiedSimilitudeDatum` and copies of the ground field, every extension factor, and every base and upper coefficient field. It produces another such datum over the copied ground field. If the chosen universe bounds all the old index universes, every index and field in the new datum lies in that universe.

`extension` gives each copied field its scalar action via the ground field and component equivalences. The finite degree follows by invariance of finrank. The two valuation identities of `LocalField.Copy` on the component and the ground field transfer unramifiedness. `multiplier_map` gives compatibility with scalars on the full product.

`cyclicAut` and `cyclicAut_cyclic` generalize the semilinear transport in `SimilitudeGlobalRealizationCyclic` to independent universes. Conjugation of automorphisms gives an injective homomorphism, preserving the generator order. The fixed elements are the transported scalars. The degree follows from finrank invariance.

The two models are obtained by `ModelCopy.model`. The extension of coefficients is conjugated by the product equivalences, which gives its component maps and closed embedding. Compatibility with the involution and the scalar maps follows by applying the upper coefficient equivalence. `Brauer.tensorSemilinearEquiv` changes the tensor product over the copied field to the original tensor product. On pure tensors the old tensor coordinate formula then gives the new one.

This construction derives from `UnramifiedSimilitude` for the cyclic local setting of Kottwitz (1986), §4, pp. 249–250 and the similitude groups in Clozel (1990), §6.1, pp. 282–285. The use of independent universes is internal to the formalization.
