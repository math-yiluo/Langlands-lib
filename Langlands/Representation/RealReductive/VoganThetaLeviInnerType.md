# Inner type of a theta-stable Levi

`VoganThetaParabolic.levi_isInnerType` shows that the real Levi of a
theta-stable parabolic in a group of inner type is of inner type. The
argument uses the grading and the splitting of the projection in
`Vogan.ThetaParabolic`. It extends the method of `LeviInnerType` to the
compact grading in that definition.

Choose `gradingElement` $T=iZ$ from the compact grading. Its adjoint
operator has spanning real eigenspaces, with zero space the image of the
complex Levi algebra. The nonnegative part is the parabolic. Indeed the
positive part is the kernel of the projection in ambient coordinates, and
subtracting the included projection from a parabolic vector leaves an
element of that kernel.

The complex Levi inclusion intertwines the adjoint actions, by the equality
of the two embeddings in the ambient algebra and extension of scalars. In
particular every real normalizer element preserves the image of the Levi.
Since $T$ itself lies in this image and commutes with it, the translates of
$T$ commute pairwise. The normalizer preserves the nonnegative part by
definition. Thus `RealGrading.exists_invariant` gives, for each normalizer
element, a grading operator commuting with its adjoint action whose zero
space is contained in the complex Levi image. Apply `inner_of_graded_inclusion`
using the positive adjoint form of the ambient group. The Levi inclusion
is injective by the projection identity, so the induced automorphism of
the Levi is inner.

For `VoganCharacterData.HasThetaStableData.inducing_decomposition`, the
connected real points condition carried by the character gives inner type
of the ambient group. The preceding theorem supplies the hypothesis on
the Levi in `exists_isInducingPrincipalSeriesDecomposition`, giving the
finite decomposition of the inducing principal series for these data.
