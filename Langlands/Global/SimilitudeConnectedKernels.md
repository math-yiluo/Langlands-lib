# Connected norm-multiplier kernels

For a rational central simple algebra \(B\) with an involution of the second
kind, the fixed field \(F\) of the involution on the center is a finite
separable extension of \(\mathbb Q\). The isomorphisms
`rationalSpecialUnitaryGroupSchemeIso` and
`rationalTwistSpecialUnitaryGroupSchemeIso` specialize
`restrictedNormMultiplierKernelIso` to the involution and its hermitian twist.
Each kernel is the restriction of scalars from \(F\) of the special unitary
scheme for the corresponding involution.

Both involutions induce the same quadratic conjugation on the center.
`UnitaryAlgebra.isConnectedReductive_of_secondKind` gives connected
reductivity over \(F\). Finite separable Weil restriction preserves connected
reductivity by `AffineWeil.isConnectedReductive_restriction`. The kernels
are therefore smooth, affine and connected over \(\mathbb Q\), which gives
the geometric connectedness instances. These instances supply the kernel
hypotheses of `isOpenMap_rationalNormMultiplierHom` and
`isOpenMap_rationalTwistNormMultiplierHom`.
