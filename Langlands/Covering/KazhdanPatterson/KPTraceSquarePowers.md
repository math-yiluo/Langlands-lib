# Positive square powers detecting an ordinary source at infinity

This module builds, for an ordinary cuspidal source `S : KPLinearIndex K r` of
`GL_{r+1}` over a number field `K` and for any choice of Haar measures `m v` on the
groups `GL_{r+1}(K_v)` at the infinite places `v`, a family of smooth compactly supported
kernels on the infinite adelic group whose convolution powers are scaled copies of each
other and whose first member acts nonzero on the infinite factor of the source. In the
notation of `KPTraceLinearPowers` (module `Langlands.Covering.KazhdanPatterson.KPTraceLinearPowers`)
the main result is

* `exists_kpSquarePowers`: there are smooth local tests `b_v` such that
  `KPTraceLinearPowers S (kpSquarePowerKernel m hb) (haarScalarFactor ν δ)`, where `ν` is the
  fixed left Haar measure `leftHaarMeasure K (r+1)` on the infinite adelic group and `δ` is
  the product `infiniteAdelicProductHaar K (r+1) m` of the local measures.

The construction is the classical positivity argument for unitary representations: for a
test `b` write `b^♯(x) = conj (b x⁻¹)`; then the operator of `b^♯ ⋆ b` in a unitary
representation is `T^* T`, where `T` is the operator of `b`, and `T^* T = 0` forces
`T = 0` by the C*-identity.

## Local squares

For an infinite place `v`, a Haar measure `m` on `GL_{r+1}(K_v)` and a compactly
supported continuous `b`:

* `kpLocalSquare v m b` is the convolution `b^♯ ⋆ b` (`infiniteCompactConvolution` of
  `infiniteConjInvTest v (r+1) b` and `b`);
* `kpLocalSquare_inv`: `q(x⁻¹) = conj (q x)` for `q = b^♯ ⋆ b`; the proof conjugates the
  convolution integral and substitutes `y ↦ x y` using left invariance of `m`;
* `kpLocalSquarePower v m b j` is the `j`-th positive convolution power of the square
  (`infiniteCompactConvolutionPower`, with `j + 1` factors), with
  `kpLocalSquarePower_zero` and `kpLocalSquarePower_succ` the recursion
  `P_{j+1} = q ⋆ P_j`;
* `isSmoothInfiniteLocalTest_kpLocalSquare` and `isSmoothInfiniteLocalTest_kpLocalSquarePower`
  keep smoothness, from the smoothness of conjugate inversions and convolutions in
  `Langlands.TraceFormula.LowerArchimedeanPositivityOperators`.

`IsSmoothInfiniteLocalTest.mem_smoothFunctions` reads a smooth local test at one infinite
place, composed with the evaluation at that place, as a smooth function on the infinite
adelic group; the proof separates real and complex places and composes with the smooth
projections `realPlaceGLProjection` and `complexPlaceGLProjection`.

## The global family

For local measures `m` and local tests `b`:

* `kpSquareFamily m b j` is the family over all places that is `kpLocalSquarePower v (m v) (b v) j`
  at an infinite place `v` and zero at the finite places;
* `kpSquarePowerKernel m hb j` is the tensor of the local powers as a `SmoothCompactKernel`
  (`archimedeanSmoothTensor`), for smooth local tests (`hb`);
* `kpSquareFamily_realizes`, `kpSquareFamily_smooth` and `kpSquareFamily_test` say that the
  family realizes the kernel in the sense of `RealizesKPSourceKernel`, is smooth in the sense
  of `kpTraceLinearArchSmooth`, and is continuous with compact support at each infinite place.

`kpSquarePowerKernel_isScaledPowerFamily` proves
`IsScaledPowerFamily ν (fun j => kpSquarePowerKernel m hb j) (haarScalarFactor ν δ)`. The
`j`-th positive convolution power of the tensor for the product measure `δ` is the tensor
of the local `j`-th powers (`convolution_archimedeanTensorTest`); since `ν` is the multiple
`haarScalarFactor ν δ • δ`, each convolution for `ν` contributes this factor once. The
self-adjointness `f(x⁻¹) = conj (f x)` of the first kernel is the product of the local
identities `kpLocalSquare_inv`.

## Nonvanishing on the source

`kpSquarePowerKernel_operator_ne_zero` takes smooth local convolutions `B v`
(`SmoothInfiniteLocalConvolution`) whose values detect the source,
`HasKPInfiniteSourceTrace S (kpSourceConvolution B)`, and proves that the operator
`kpLinearInfiniteOperator S` of the first square kernel built from the values `(B v).value`
is nonzero. The proof works in any irreducible unitary representation `π` with an
integrated operator `T` for `ν`. For the product measure `δ` the integrated action of a
kernel is `haarScalarFactor δ ν` times `T`. By
`integratedIsometricAction_archimedeanPositivePower` the action of the first square kernel is
`A^* A`, where `A` is the action of the tensor of the `(B v).value`, and this tensor is the
detecting kernel. If the operator of the square kernel vanished, then `A^* A = 0`, hence
`A = 0` (`star_mul_self_eq_zero`), so the detecting kernel would act by zero and have trace
zero.

`exists_kpSquarePowers` combines this with `HasKPInfiniteSourceTrace.exists_convolutions`,
which supplies detecting smooth local convolutions for every choice of local Haar measures.
