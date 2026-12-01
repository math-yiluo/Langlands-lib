# The Lie dimension of the quasi-split `SU_3`

Module `Langlands.Geometry.Building.SU3Regression.LieDimension`, namespaces
`Langlands.GroupScheme.SpecialLinear` and `Langlands.GroupScheme.HermitianRoot.SchemeModel`.

## Content

`Lie.dimension G` is the dimension over `k` of the Lie algebra `lieKernel G k` of a group scheme
`G` over a field `k`.

- `SpecialLinear.lieMatrixTraceZeroEquiv n k` is a `k`-linear isomorphism from the Lie algebra
  of `SpecialLinear.groupScheme n (CommRingCat.of k)` (that is, of `SL_n` over `k`) onto the
  kernel of the trace `Matrix.traceLinearMap n k k`: the trace-zero `n × n` matrices.
- `SpecialLinear.lieDimension_groupScheme`: for a nonempty finite index type `n`,
  `Lie.dimension (SL_n over k) = #n ^ 2 - 1`.
- `HermitianRoot.SchemeModel.lieDimension_groupScheme`: let `L/k` be a separable quadratic
  extension, `H` a diagonal Hermitian form for the nontrivial automorphism of `L/k` with middle
  index type `Middle`, and `w`, `hw` the weights of `H`. The special unitary group
  `HermitianRoot.SchemeModel.groupScheme k L H w hw` has
  `Lie.dimension = (#Middle + 2) ^ 2 - 1`.
- `HermitianRoot.SchemeModel.lieDimension_groupScheme_unit`: with one middle index
  (`Middle = Unit`, the quasi-split `SU_3`), the Lie dimension is `8`.

The module also has a private local instance `affineBaseChange`: the base change of a group
scheme that is affine over its base is affine over the new base.

### Mathematical origin

The Lie algebra of `SL_n` is the space of trace-zero matrices, of dimension `n² − 1`. The
quasi-split unitary group becomes `SL_{#Middle + 2}` over the splitting field `L`, and the
dimension of the Lie algebra is invariant under field extension. These are standard facts; the
module proves them for the Library's group schemes.

## Proofs

- `lieMatrixTraceZeroEquiv`: `SpecialLinear.lieMatrix` sends a Lie algebra element to its matrix,
  which has trace zero (`SpecialLinear.trace_lieMatrix`). It is injective
  (`SpecialLinear.lieMatrix_injective`), and every trace-zero matrix is reached
  (`SpecialLinear.exists_lieMatrix_eq`). The equivalence is `LinearEquiv.ofBijective` of the
  corestriction.
- `SpecialLinear.lieDimension_groupScheme`: by `lieMatrixTraceZeroEquiv` the Lie dimension is the
  dimension of the kernel of the trace. The trace is surjective (the diagonal matrix with one
  entry `c` has trace `c`), so rank–nullity (`LinearMap.finrank_range_add_finrank_ker`) gives
  `1 + dim ker = #n · #n` (`Module.finrank_matrix`).
- `HermitianRoot.SchemeModel.lieDimension_groupScheme`: the group is affine and smooth
  (`isAffineHom_groupScheme`, `smooth_groupScheme`). Its base change to `L`,
  `baseChangeGroupScheme k L H w hw`, has the same Lie dimension
  (`TorusExistence.finrank_lieKernel_baseChange`). The splitting isomorphism `splittingIso`
  identifies this base change with `SpecialLinear.groupScheme (Index Middle)` over `L`, and
  isomorphic groups have equal Lie dimensions (`Lie.dimension_eq_of_iso`). The index type
  `Index Middle` has `#Middle + 2` elements, and `SpecialLinear.lieDimension_groupScheme`
  finishes the computation.
- `lieDimension_groupScheme_unit`: the previous formula with `#Unit = 1`: `3 ^ 2 - 1 = 8`.
