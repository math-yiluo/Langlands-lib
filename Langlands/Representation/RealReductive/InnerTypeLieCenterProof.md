# The Lie algebra center under inner type

`Langlands.RealReductive.innerTypeLieCenter` proves `InnerTypeLieCenterStatement`.
The tensor `1 ⊗ X` of a central real vector is central in the complexification.
This follows by checking brackets on pure tensors and using additivity.

The proof takes the exponential of each complex adjoint endomorphism in a finite
basis. The inverse coordinate map is continuous for the module topology, so it
transports the matrix exponential series to the exponential on endomorphisms.
When an adjoint endomorphism kills a vector, every positive power kills it too.
Evaluating the series on that vector leaves only the constant term. The subgroup
stabilizing the central tensor therefore contains every exponential generator of
`innerAutomorphismGroup`.

The inner-type hypothesis puts the complexified adjoint action in this subgroup.
Applying the tensor map induced by `Complex.reLm` then recovers the equality on
the original real vectors. This proves the Lie algebra consequence of the
connected-type hypothesis in Borel–Wallach, §0.3.1, in the form of Wallach's
condition on the center in *Real Reductive Groups I*, §2.2.1.
