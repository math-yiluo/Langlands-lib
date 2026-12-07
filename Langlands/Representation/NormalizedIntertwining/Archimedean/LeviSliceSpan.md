# Spans of slices and of their partial functions

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviSliceSpan`.

Let `B` be a block shape of `N`, `M = ∏_i GL_{N_i}(F)` its block Levi (`F = ℝ` or `ℂ`), `π` blocks
of shape `B` and `s` a parameter. This module provides the finite-dimensional spaces on which the
surjectivity half of parabolic induction of distributional quotients interpolates.

## Partial functions

For a space `E` of functions on `M` and a block `i`, `partialSpan E i` is the span of the partial
functions `leviPartialEvaluation m i φ = (x ↦ φ(m with its block i replaced by x))` for `φ ∈ E` and
`m ∈ M`. (`leviPartialEvaluation` is defined in the module `CompactLeviSlice`.)

- `leviPartialEvaluation_mem_partialSpan`: these partial functions lie in `partialSpan E i`.
- `partialSpan_le_space`: if `E ≤ π_1 ⊗ ⋯ ⊗ π_m` (`leviProduct π`), then
  `partialSpan E i ≤ (π i).space`.
- `leviPartialEvaluation_prod`: the partial function of `m' ↦ ∏_j v_j(m'_j)` is
  `(∏_{j ≠ i} v_j(m_j)) · v_i`.
- `finiteDimensional_partialSpan`: if `E` is finite-dimensional and `E ≤ leviProduct π`, then
  `partialSpan E i` is finite-dimensional.
- `rightTranslation_mem_partialSpan`: if `E` is stable under `φ ↦ φ(· mulSingle_i(k))` for
  `k ∈ K_{N_i}`, then `partialSpan E i` is stable under right translation by `K_{N_i}`.
- `partialSpan_le_KFinite`: under both hypotheses, `partialSpan E i` consists of `K_{N_i}`-finite
  functions of `π_i`: `partialSpan E i ≤ (π i).KFinite`.

## Slices at the points of `K`

`sliceSpan B s f` is the span of the slices `slice B s f κ` for `κ ∈ K = unitaryCompact F N`.

- `slice_mem_sliceSpan`: `slice B s f κ ∈ sliceSpan B s f` for `κ ∈ K`.
- `finiteDimensional_sliceSpan`: if `f` is `K`-finite, `sliceSpan B s f` is finite-dimensional.
- `sliceSpan_le_leviProduct`: if `f` lies in the covariant functions of `π` and `s`, then
  `sliceSpan B s f ≤ leviProduct π`.
- `mul_compact_mem_sliceSpan`: `sliceSpan B s f` is stable under right translation by every
  `q ∈ M` with all blocks in the unitary compact subgroups; `mulSingle_mem_sliceSpan` is the case
  `q = mulSingle_i(k)`.
- `continuous_of_mem_leviProduct`: the functions of `leviProduct π` are continuous.

## Proofs

`finiteDimensional_partialSpan`: `E` is spanned by a finite set `S₀` (`Submodule.fg_iff_finiteDimensional`).
Each `x ∈ S₀` lies in `leviProduct π`, so it is a finite combination
`x = ∑_k a_k ∏_j v_{k,j}(m_j)` with `v_{k,j} ∈ π_j` (`Submodule.mem_span_set'`). Let `V` be the span of
the finitely many functions `v_{k,i}` (over all `x ∈ S₀` and `k`). For fixed `m` the map
`leviPartialEvaluation m i` is linear and sends each product to a multiple of its factor `v_{k,i}`
(`leviPartialEvaluation_prod`), so it maps `span S₀ = E` into `V`. Hence `partialSpan E i ≤ V`,
which is finite-dimensional.

`rightTranslation_mem_partialSpan`: right translation by `k` is linear, so it suffices to treat the
generators, and `(x ↦ φ(m with x k at i)) = leviPartialEvaluation m i (φ(· mulSingle_i(k)))`
because `(m with x at i) · mulSingle_i(k) = m with x k at i`.

`partialSpan_le_KFinite`: the right translates by `K_{N_i}` of an element of `partialSpan E i`
stay in this finite-dimensional space, so they span a finite-dimensional space.

`finiteDimensional_sliceSpan`: `slice B s f κ = sliceOne(R(κ) f)` for the linear map
`sliceOne = slice B s · 1` (`PrincipalSeries.slice_rightTranslation_one`), so `sliceSpan B s f` lies
in the image under `sliceOne` of the finite-dimensional span of the right `K`-translates of `f`.

`mul_compact_mem_sliceSpan`: `slice B s f κ (x q) = slice B s f (ι(q) κ) x` for `q` with unitary
blocks (`PrincipalSeries.slice_mul_unitary`), and `ι(q) κ ∈ K`; the map `φ ↦ φ(· q)` is linear.

`continuous_of_mem_leviProduct`: induction on the span; the generators are finite products of the
continuous (smooth) functions `v_j` composed with the projections `m ↦ m_j`.
