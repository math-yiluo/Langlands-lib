# The marking character is determined by the formal sum

`sumDet` is the product of the Weil determinants of the local labels,
raising each to the dimension of its Arthur factor. This is the
restriction to the Weil group suggested by the tensor convention for
`Parameter.GlobalGL.Block`. Each copy in the multiset contributes.
`Parameter.determinantLClass` already descends to simultaneous conjugacy
classes. The formula therefore makes no choices of representatives.

In `sumDet_assemble` the Arthur dimensions are all one. Evaluating the
product gives the product over the rows. In `sumDet_representatives`
pull this character back along the Weil projection. At a finite place
`Parameter.determinantLClass_apply` allows one to compute with the
whole local source, including the Deligne coordinate. At an archimedean
place the projection is the identity.

`standardMap_det` computes the determinant on a source element $t$ as
$\det(g)\,\xi(t)^n\det(h)$, where $n$ is the dimension of the right
block. The reindexing in `standardMap_blocks` preserves the determinant,
and the scalar on the right contributes the indicated power. By the
unequal-block determinant formula `Blocks.det`, `Presents.det` identifies
this expression with the pulled-back `sumDet`.

Under `StandardImage` with $\eta^2=1$, `StandardImage.det` proves that
the pullback equals $\eta$. In even right dimension the embedding
character is trivial and the second determinant is $\eta$. In odd
right dimension both determinants are trivial and the odd power of
$\eta$ equals $\eta$. This proves `StandardImage.unique` even for two
different shapes presenting the same formal sum.

`FiniteStandardImage.det` evaluates this identity at the trivial Deligne
coordinate. For a fixed reciprocity convention `artin_surjective` gives
`FiniteStandardImage.unique` on the entire multiplicative group of the
completion. This concludes equality of the characters even if different
discriminant representatives were supplied.
