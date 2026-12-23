# One general linear slot in an external tensor product

`ClassicalExternalGeneratorsStatement` is the pure external tensor product counterpart of `ClassicalTensorGeneratorsStatement`. It supplies the spanning calculation for wing inducing models in the p-adic application of AGIKMS v3, Appendix A.6, Lemma A.6.1 and §1.7. The archimedean case is separate.

Suppose a representation pulls back under a product homomorphism to an external tensor product of general linear representations. Fix one slot with an Artin parameter, a Weil lift of minus one, and triangular coordinates for either orientation of the chosen block cocharacter. The `GLBlocks.generators` for the image of that slot's scalar minus one span the representation. The claim uses no residual group or tensor factor.

The underlying observation is that fixing every other slot in a pure tensor gives a linear intertwining map from the chosen slot. The parameter occurrence identifies this slot with the actual general linear representative. Varying the fixed vectors then reaches every pure tensor.
