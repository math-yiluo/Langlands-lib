# Specializing the Lie character on the imaginary quadratic generator

For a CM type on a field `M` over `K`, `cmType_prod` groups a product over the type by restriction to `K`. Each value indexed by an embedding of `K` occurs to the power `VirtualForms.cmMultiplicity` at that embedding. The proof identifies the fibre of restriction with algebra homomorphisms for the indicated algebra structure on the complex numbers.

`WittClosure.traitResidue` embeds the residue field of a `CMTypeTrait` into the given Witt residue field. The trait embedding takes integral values. Composing it with reduction kills the residue characteristic, so the kernel is the maximal ideal of the discrete valuation ring, as in the residue map argument of `Langlands.AbelianScheme.CMType.Ranks`. `trait_character` transfers the defining polynomial identity of the trait to the valuation ring by injectivity, reduces its coefficients, and uses base change of the Lie characteristic polynomial.

For a `WittQuadratic` datum, `special_character` evaluates this identity on the image of its integral generator through the imaginary quadratic field, `K` and `M`. The Harris section and its conjugate enumerate the embeddings of `K`. Their restrictions label the two reduced Witt roots. Grouping by restriction therefore gives two linear factors raised to the sums of the corresponding CM multiplicities. `geometric_character` gives the same formula for the geometric fibre when the residue field algebra is induced by `traitResidue`.

These formulas derive the characteristic polynomial needed for the Frobenius component calculation from the specified CM model, without any assumption that the original CM type is induced.
