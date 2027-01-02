# Lifting a matrix formula from a root coordinate

`MatrixRoot` describes a continuous multiplicative matrix formula on
$\mathrm{SL}_2(K)$ preserving the identity. It must carry unitary elements
to dagger-unitary matrices and dagger must exchange the triangular matrices
with conjugated parameter. A linear matrix coordinate detects zero on the
specified ray space, reads off the upper parameter and identifies
exponentials of ray vectors with the corresponding upper matrices.

`MatrixRoot.mem` proves membership of every such matrix in the image of the
real reductive group when the direction is a root direction and its ambient
Lie algebra is closed under $K$-scalars. A nonzero vector of a constituent
root space has nonzero coordinate and can be scaled within that space to
any coordinate. Exponentiating yields the upper matrices in the group image.
Dagger stability of the image gives the lower ones. Mathlib's
`Matrix.SL2.transvection_induction` now gives the assertion on all matrices
in the formula.

`MatrixRoot.lift` uses faithfulness to recover a homomorphism from these
preimages. Its composition with the defining embedding has continuous
matrix and inverse matrix coordinates by continuity of the formula and
inversion on $\mathrm{SL}_2(K)$. `lift_val` recovers the original matrices.
Thus `coordinate` supplies `RayCoordinate`, `images` gives the embedded
upper coordinate and exact opposite root images, and `compact` gives
membership in the maximal compact on unitary elements.
