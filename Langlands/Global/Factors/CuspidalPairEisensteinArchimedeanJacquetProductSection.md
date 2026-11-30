# Products of local induced sections over the archimedean places

The module proves `isInducedSection_placeProduct` in the namespace
`Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet`. Take the following data:

- inducing spaces `W`, `W'` of smooth functions on \(\mathrm{GL}_{r+1}(F_\infty)\) and
  \(\mathrm{GL}_{t+1}(F_\infty)\);
- local spaces `W1R v`, `W2R v` at the real places and `W1C w`, `W2C w` at the complex places;
- functions `fR v` on \(\mathrm{GL}_{r+t+2}(\mathbb R)\) and `fC w` on
  \(\mathrm{GL}_{r+t+2}(\mathbb C)\).

Assume two conditions:

1. every product `placeProduct (r + 1)` of functions from the `W1R v` and `W1C w` is the
   underlying function of an element of `W`, and likewise for `W'` with `W2R v`, `W2C w` and
   `placeProduct (t + 1)`;
2. every `fR v` satisfies `LocalJacquet.IsInducedSection ℝ r t` for the local Levi product span
   `LocalJacquet.leviProductSpan ℝ r t (W1R v) (W2R v)`, and every `fC w` satisfies the
   complex analogue.

Then `placeProduct (r + t + 2) fR fC` is the underlying function of a smooth function `f` with
`IsInducedSection (leviWhittakerSpace W W') f` in the sense of
[CuspidalPairEisensteinArchimedeanJacquetStatement](CuspidalPairEisensteinArchimedeanJacquetStatement.md).
The local notions are those of
[CuspidalPairEisensteinArchimedeanLocalJacquetStatement](CuspidalPairEisensteinArchimedeanLocalJacquetStatement.md),
and `placeProduct` is defined in
[CuspidalPairEisensteinArchimedeanJacquetComparison](CuspidalPairEisensteinArchimedeanJacquetComparison.md).

## Proof

The four parts of `IsInducedSection` are proved separately.

1. *Smoothness* (`placeProduct_mem_smoothFunctions`). In the mixed coordinates
   `archimedeanGLCoordinates`, the product is a product of the `fR v` and `fC w` composed with
   the smooth projections `ArchimedeanGL.realPlaceGLProjection` and
   `ArchimedeanGL.complexPlaceGLProjection` (`placeProduct_coordinates`,
   `ArchimedeanGL.contMDiff_realPlaceGLProjection`). Finite products of smooth complex-valued
   functions are smooth (`contMDiff_complex_mul`, `contMDiff_complex_prod`, through the bounded
   bilinear multiplication of `ℂ`).
2. *Unipotent invariance* (`placeProduct_unipotent_mul`). The components of an element of the
   archimedean unipotent radical lie in the local unipotent subgroups
   (`map_mem_unipotentSubgroup` of
   [CuspidalPairEisensteinArchimedeanJacquetPlaces](CuspidalPairEisensteinArchimedeanJacquetPlaces.md)),
   and the components are multiplicative.
3. *Slices*. By `infiniteNormalizedSlice_placeProduct` the global normalized slice at
   \(k\) is the product over the places of the local normalized slices
   `LocalJacquet.normalizedSlice` at the components of \(k\), evaluated at the components of the
   Levi element. The proof uses the factorization `leviHalfCharacter_leviPair_one` of the half
   modulus. Each local slice lies in its local Levi product span because the components of
   \(k\) are unitary (`realComponent_mem_unitaryCompact`).
   `slice_mem_leviWhittakerSpace` then proves that such a product of local elements lies in
   `leviWhittakerSpace W W'`. A finite product of elements of spans lies in the span of the
   products of generators (`prod_mem_span_prod`, from `Submodule.prod_span`). A product of
   local generators \(m\mapsto W_{1,v}(m_{1,v})W_{2,v}(m_{2,v})\) regroups as
   \(\bigl(\prod_v W_{1,v}\bigr)(m_1)\cdot\bigl(\prod_v W_{2,v}\bigr)(m_2)\), a generator of
   `leviWhittakerSpace W W'` by hypothesis 1.
4. *Compact finiteness* (`placeProduct_isFiniteVector`). A right translate of the product by
   \(k\) in the standard compact subgroup is the product of the local right translates by the
   components of \(k\). It therefore lies in the product submodule
   \(\prod_v V_v\cdot\prod_w V_w\) of the pulled-back local translate spans. That submodule is
   finitely generated (`fg_finset_prod`, `Submodule.FG.mul`), hence finite-dimensional. The
   orbit span of `compactRightAction` is contained in its preimage, so it is
   finite-dimensional, which is `FiniteVectors.IsFiniteVector`.

The module contains theorems only and states no new proposition.
