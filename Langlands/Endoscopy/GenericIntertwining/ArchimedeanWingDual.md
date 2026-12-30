# Bounded type D parameters of a maximal isotropic completion

Use the split coordinates in which the last flag space is spanned by
the first \(m+1\) axes. `wingLevel` uses the level
`ClassicalTits.Even.Geometry.raw c.finish` with trivial Galois action
and no component extension. This corresponds to the choice of the
first maximal isotropic half in `ArchimedeanWingLevi`. The construction
is for the completed flag. If `c.last = m`, the last block is the
split special orthogonal plane in general linear coordinates. This
parameter contains no extension by the middle reflection required in
AGIKMS §1.2 for the full group in that case.

For continuous block homomorphisms \(\phi_i\) with common source,
`wingAssembly` places these matrices on the flag quotients and their
inverse transposes on the paired quotients. The result is a
`ClassicalAdjoint.Parameter` with split action. The formula is
multiplicative because `wingMatrix` is a group homomorphism. Its
values preserve the dual form and have determinant one by
`wingMatrix_mem` and `mem_even_group`.

## Support on the dual Levi

For two distinct positions in the same block the labels coincide.
They cannot be opposite positions, since reversal negates the label
and `EvenOrthogonal.MatrixModel.cutLabel_finish_ne_zero` excludes zero.
Put the positions in increasing order. The result `Even.BasedTransport.coroot_of_pair`
expresses their exponent difference as pairing with a positive
coroot. By `Even.Geometry.raw_exp` the pairing vanishes at the level,
so this is a positive coroot of the Levi. The definition of its split
center gives vanishing there as well. The two coordinate weights have
equal restrictions. This proves the required block condition on
every nonzero entry.

## Boundedness and changes of basis

The product of the compact closures of the block images maps
continuously into the ambient general linear group. Its image contains
the closure of the assembled range. Injectivity of the block embedding
recovers all labelled factors, and independent conjugations of the
blocks assemble into conjugation by the same embedding.

`realWingParameter` and `complexWingParameter` apply this construction
to the product data of `ArchimedeanGLProduct`. For a real block,
`IsRealMatrixParameter.tempered` gives compact closure. For a complex
block, `IsGLCharacterParameter.unitary` and
`isCompact_closure_glParameter` give the corresponding fact for the
diagonal character model. Thus the bounded parameter has a specified
matrix on every Weil element in either field.
