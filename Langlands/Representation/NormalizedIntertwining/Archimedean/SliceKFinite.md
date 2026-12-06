# Slices of `K`-finite vectors of `I(π, s)` at points of `K`

For a block shape `B` of `N` and blocks `π` (module `Archimedean.Basic`), a vector `f` of the
induced space `I(π, s)` has at each `g ∈ GL_N(F)` a slice `slice B s f g`, the function
`m ↦ δ_s(m)⁻¹ f(m g)` on the block Levi `∏_i GL_{N_i}(F)`, where `δ_s = inducingCharacter B s`
and `m g` means `B.leviEmbedding F m * g`. The definition of `inducedSpace` (through
`covariantFunctions`) asks that all slices lie in `leviProduct π`, the span of products of
vectors of the block spaces. This module shows that for `K`-finite `f` the slices at points
`k ∈ K` lie in the smaller space
`kFiniteLeviProduct π`, the span of products of `K`-finite vectors of the blocks, which is the
algebraic tensor product of the `(𝔤, K)`-modules of the blocks.

## Definition

`slicePartial s k₀ i m`: the linear map sending a function `h` on `GL_N(F)` to the partial
function `x ↦ (slice B s h k₀)(m with m_i = x)` on `GL_{N_i}(F)`.

## Main results

- `leviProduct_eq_productSpan` and `kFiniteLeviProduct_eq_productSpan`: the two spans of
  `Archimedean.Basic` are `productSpan` (module `ProductSpanPartial`) of the block spaces and of
  the spaces of `K`-finite vectors.
- `slice_partial_mem_KFinite`: for `f ∈ inducedKFinite π s`, `k₀ ∈ K`, a block index `i` and
  `m` in the Levi, the partial function `x ↦ (slice of f at k₀)(m with m_i = x)` is a `K`-finite
  vector of `π i`.
- `slice_mem_kFiniteLeviProduct`: for `f ∈ inducedKFinite π s` and `k ∈ K`,
  `slice B s f k ∈ kFiniteLeviProduct π`.

## Proof

The partial function lies in the space of `π i` by `partial_mem_of_mem_productSpan`, since the
slice lies in `leviProduct π`. For `K`-finiteness, let `u ∈ K_i = O(N_i)` or `U(N_i)` and let
`q` be the element of `∏_j K_j` equal to `u` in the coordinate `i` and to `1` elsewhere, with
image `l` in `GL_N(F)` (`compactLeviEmbedding`). Put `k' = k₀⁻¹ l k₀ ∈ K`. Then
`(m with m_i = x u) = (m with m_i = x) q`, and `|det u|_F = 1` for unitary `u`, so the inducing
character `δ_s` does not change under right multiplication by `q`. Hence the right translate by
`u` of the partial function of `f` at `k₀` is the partial function at `k₀` of the right translate
of `f` by `k'`. The partial evaluation `slicePartial` is linear in `f`, so the right translates of the partial
function lie in the image of the span of the right translates of `f` by `K`. That span is finite
dimensional because `f` is `K`-finite.

`slice_mem_kFiniteLeviProduct` then follows from `mem_productSpan_of_partial` with
`V i = (π i).space` and `W i = (π i).KFinite`.

The two private lemmas say that `|det k|_F = 1` for `k ∈ K_n` (from `k kᴴ = 1`) and that the
inducing character is unchanged by right multiplication with an element of `∏_i K_i`.
