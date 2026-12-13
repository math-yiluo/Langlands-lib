# Trace vanishing on essentially square-integrable products

`KPEssentiallyDiscreteFactor` means an irreducible genuine representation
that is essentially square-integrable modulo the centre for each quotient Haar
measure. The character witnessing essential square-integrability may depend
on the measure.

`KPEssentiallyDiscreteFactor.exists_discrete_twist` gives a single real
determinant exponent making such an admissible factor of positive rank
square-integrable modulo the centre for every quotient Haar measure. Take
the central character of the irreducible representation. Choose the exponent
by `exists_kpRealPowerCharacter_unitaryCentralCharacter`. Twisting preserves
essential square-integrability by `essentiallySquareIntegrableModuloCenter_twist`,
and `kp_squareIntegrable_of_unitary_center` now applies separately to each
measure.

`KPTemperedTraceVanishing.discreteProduct` uses the family of cocycles and
local splittings of `KPSquareIntegrableProductTemperedStatement`. For any
product `IsKPInducedProduct` of essentially discrete factors, the trace of
a test function vanishes if all irreducible tempered traces vanish. This is
a statement about the whole induced representation.

To prove it, choose the preceding exponents block by block. The Levi witness
twisted by their block character is a metaplectic tensor product of discrete
factors by `IsGenuineMetaplecticTensorProduct.blockRealPowerTwist`.
`tempered_unitaryBlockInduction` supplies temperedness after every further
unitary postcomposition of that same block character. Apply
`KPTemperedTraceVanishing.blockTwist` to the new Levi witness and take the
postcomposition to be inversion. The two twists cancel by `kpBlockTwistCancelIso`.
Inducing this isomorphism and composing with the product isomorphism identifies
the resulting trace with the one in the assertion.
