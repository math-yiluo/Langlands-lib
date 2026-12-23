# Scalar comparison on the standard module

For the action on the ordered standard module in the geometric calculation of
AGIKMS §4.3 (pp. 84–86), `Columns.scalar` applies the scalar endomorphism
theorem to the standard module itself, using the given identification of its
product of columns. The rank is positive throughout these results.

If the group automorphism is involutive, the square of the twisted operator
is equivariant, hence scalar. A nonzero Whittaker functional fixed by the
operator forces that scalar to be one. This gives `Columns.square`.

A `Columns.KernelModel` consists of a representation equivalence from the
pullback by the twist to the original module, preserving and reflecting
vanishing of the sections at the identity. Composing it with the specified
twisted operator gives another equivariant endomorphism. Invertibility allows
the scalar to be chosen nonzero, including in the zero space where one can
choose one. By linearity of evaluation, `KernelModel.value_zero` transfers
the vanishing criterion to the specified operator. Thus the calculation of
this kernel can use an auxiliary equivalence without computing its
Whittaker normalization.
