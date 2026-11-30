# Products of local Whittaker functions in the archimedean Whittaker space

The module proves `exists_whittakerSpace_placeProduct` in the namespace
`Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet`. Let `T` be an actual cuspidal
realization of `GL_(r+1)` over a number field `F` with compact adele quotient, `ψ` a standard
additive character, and `S` a finite set of finite places. Suppose the archimedean Whittaker
space `whittakerSpace T ψ hψ S` of
[CuspidalPairEisensteinArchimedeanJacquetStatement](CuspidalPairEisensteinArchimedeanJacquetStatement.md)
is nonzero. Choose:

- standard-module parameters `dR v` of `T` at the real places and `dC w` at the complex places
  (`HasRealPlaceParameter`, `HasComplexPlaceParameter`);
- additive components `aR v`, `aC w` of `CuspidalPairEisensteinLocalNumerator.unitaryCharacter ψ hψ`
  (`IsRealAdditiveComponent`, `IsComplexAdditiveComponent`);
- functions `WR v ∈ realWhittakerModel r (dR v) (aR v)` and
  `WC w ∈ complexWhittakerModel r (dC w) (aC w)`.

Then some element `f` of `whittakerSpace T ψ hψ S` satisfies
\[
f(g)=\prod_{v\ \text{real}} W_v(g_v)\prod_{w\ \text{complex}} W_w(g_w)
\qquad\text{for every } g\in \mathrm{GL}_{r+1}(F_\infty).
\]

## Definitions

- `realComponent n v g` and `complexComponent n w g` are the components of
  `g : InfiniteAdelicGL F n` at a real place `v` and at a complex place `w`. They are computed
  from the mixed coordinates `archimedeanGLCoordinates F n g` by
  `ArchimedeanGL.realPlaceGLProjection` and `ArchimedeanGL.complexPlaceGLProjection`.
- `placeProduct n WR WC g` is the product
  `(∏ v, WR v (realComponent n v g)) * ∏ w, WC w (complexComponent n w g)`.
- `placeTuple n g` is the tuple of these components indexed by `InfinitePlaceFamily.Index F`.
  `adelicPoint_eq_placeTuplePoint` identifies `adelicPoint F n (archimedeanGLCoordinates F n g) 1`
  with `placeTuplePoint n (placeTuple n g)`.

## Proof

1. *A product formula.* `eq_product_of_paired_updates'` is a finite-product lemma. Let `C(a, b)`
   be a function of two families of coordinates. Suppose that, with all but the `i`-th pair
   fixed, `C` is a multiple of `f_i(x, y)`. Suppose also that `f_i(a₀ i, b₀ i) = 1` for every
   `i`. Then `C(a, b) = C(a₀, b₀) ∏_i f_i(a_i, b_i)`. The proof changes one pair of coordinates
   at a time, by induction over finite sets of indices.
   `tensorWhittaker_eq_mul_prod` applies the lemma to the slice law `ModelData.slice` of a
   `RankinSelbergGlobal.InfiniteWhittakerSlice.ModelData`. The result factors the global
   coefficient `tensorWhittaker P hP ψ a b g` of a pure tensor as its normalized value
   `tensorWhittaker P hP ψ a b₀ 1` times `∏_i D.model i (b i) (g i)`.
2. *A spherical finite tensor with a nonzero coefficient.* `exists_spherical_coefficient_ne_zero`
   turns `whittakerSpace T ψ hψ S ≠ ⊥` into a vector `x` spherical outside `S` whose
   coefficient is nonzero at some `g₀`. Two abstract tensor lemmas then apply.
   `exists_fixed_tmul_ne_zero` expands `e.symm x` in a basis of the second tensor factor. Its
   coefficients are fixed by the operators `φ j` because `e` intertwines `φ j ⊗ 1` with `ρ j`.
   One of them gives a nonzero value of the functional. `exists_tprod_ne_zero` says that a
   linear functional on `⨂ i, s i` that vanishes on pure tensors is zero
   (`PiTensorProduct.ext`). `exists_spherical_pure_ne_zero` applies both. The isomorphism is
   `P.allPlaceTensorEquiv hP` of a cuspidal spectral presentation with irreducible admissible
   local components, and it intertwines the finite actions (`allPlaceTensorEquiv_finite`). The
   operators are the local integral subgroups at the places outside `S`. The functional is the
   Whittaker coefficient at `g₀`. The result is a finite tensor `a` with two properties: every
   `a ⊗ t` is spherical outside `S`, and some pure infinite tensor `b₁` gives a nonzero
   coefficient.
3. *Assembly.* `exists_whittakerSpace_placeProduct` combines these steps with published
   results. `cuspidalIrreducibleAdmissibleFiniteSliceExistence` and
   `CuspidalOperatorRealization.exists_presentation_of_finiteSlice` give a presentation `P`.
   `infiniteWhittakerSliceModel` gives model data `D` for the chosen parameters. By
   `realPlaceWhittakerRange` and `complexPlaceWhittakerRange`, each `WR v` and `WC w` is a
   one-place Whittaker restriction of a global vector. Then `exists_model_real` and
   `exists_model_complex` give vectors `bR v`, `bC w` with `D.model (.inl v) (bR v) = WR v` and
   `D.model (.inr w) (bC w) = WC w`. The normalizing constant `κ = tensorWhittaker P hP ψ a b₀ 1`
   is nonzero, since by step 1 the nonzero value from step 2 is a multiple of it. The vector
   `y = κ⁻¹ • e (a ⊗ ⨂ b)`, with `b` assembled from `bR` and `bC`, is spherical outside `S`. By
   step 1 its coefficient at finite identity is `placeProduct (r + 1) WR WC`.

The module contains definitions and theorems and states no new proposition.
