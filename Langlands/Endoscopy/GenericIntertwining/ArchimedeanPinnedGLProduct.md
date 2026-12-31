# Parameters of the pinned pullback on a GL product

In a completed split orthogonal chart the pinned action of a signed
block permutation differs from permutation and inverse transpose by
inner conjugations. The hypothesis on the actual inverse conjugation $\gamma$ says that
applying it to the target chart of the pinned tuple recovers the source
chart of the original tuple. This formulation uses just the two charts,
so it also applies to charts with an extra GL block from a split plane.

`PullsBackProduct.real` and `PullsBackProduct.complex` treat the action
pulled back by $\gamma$ and multiplied by the product of imaginary
determinant twists with exponents indexed by the target blocks. The
source action is unitary and has the indicated product parameter. The
conclusion includes a completed Hilbert tensor realization of this
actual twisted action and the corresponding tempered GL parameters.
Over the reals `RealLevi.IsSignedImage` describes the resulting Weil
matrices. Over the complex numbers `permuteCharacters` gives the
individual characters. In both cases the block sign selects the dual
and the exponent gives the imaginary twist. The complex case uses the
identity field automorphism, as appropriate for split orthogonal groups.

This derives the product comparison for AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, §§1.7 and 2.5,
from `ArchimedeanProductPermutation` and the pinned matrix identities in
`ArchimedeanPinnedBlocks`. `productPin` is the tuple of pinning
matrices read in the source chart. In `product_isometry` this element intertwines the two group maps by
`Unpins.act`. Its action is unitary and intertwines the two twisted
representations by `inner_pullback`. The proof transports the pure
tensor map along this isometry using `TensorRealization.changeFactors`
with the identity on each individual factor. Thus the GL identifications
from the permutation lemmas remain valid.
