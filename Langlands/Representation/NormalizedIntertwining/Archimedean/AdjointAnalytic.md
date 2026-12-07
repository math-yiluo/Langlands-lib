# Analytic lemmas for the adjoint property of the archimedean normalized operators

This module collects the analytic facts that the proof of `AdjointReductionStatement` (module
`AdjointReductionProof`) uses. They concern the compact group `K = O(N)` (`F = ℝ`) or `U(N)`
(`F = ℂ`), `unitaryCompact F N`, and the `K`-pairing
`k ↦ H(slice of u at k, slice of v at k)` of two `K`-finite induced vectors. They also cover
the numerator charts of a meromorphic family (`MeromorphicFamily`, module `Archimedean.Basic`)
at a fixed compact restriction, and the identity theorem for entire functions of one complex
variable.

## Main results

- `compactSpace_unitaryCompact_rclike`: `K` is compact, by `isCompact_unitaryCompact_set` of the module `Archimedean.AdjacentPresentation`.
- `slice_sum_smul`: `slice B s (∑ c_i • e_i) g = ∑ c_i • slice B s e_i g`.
- `exists_slice_expansion`: for `u ∈ inducedKFinite π s` there are finitely many
  `x_g ∈ GL_N(F)` and functions `e_g` on the block Levi with
  `slice B s u k = ∑_g u(x_g k) • e_g` for all `k ∈ K`.
- `continuous_slice_pairing`: for `K`-finite `u ∈ I(π₁, s₁)`, `v ∈ I(π₂, s₂)` and any
  sesquilinear form `H` (conjugate-linear in the first argument) on functions on the block
  Levis, `k ↦ H(slice B₁ s₁ u k, slice B₂ s₂ v k)` is continuous on `K`.
- `integrable_slice_pairing`: the same function is integrable for every measure on `K` that is
  finite on compact sets and defined on a σ-algebra containing the open sets.
- `linearOn_sum`: a function `Λ` additive and homogeneous on a submodule `S` satisfies
  `Λ(∑_{g ∈ T} c_g • E_g) = ∑_{g ∈ T} c_g Λ(E_g)` for `E_g ∈ S`.
- `MeromorphicFamily.exists_chartNumerator_expansion`: for a family `P` whose target blocks are
  admissible and a `K`-finite `f`, there are finitely many points `(k_g, m_g)` of `K × M'` and
  charts `E_g` in the span of `{P.chartNumerator t (compactRestriction f) | t}` with
  `P.chartNumerator t (compactRestriction f) = ∑_g (P.chartNumerator t (compactRestriction f))(k_g, m_g) • E_g`
  for every `t`.
- `MeromorphicFamily.differentiable_linearOn_chartNumerator`: if `Λ` is additive and
  homogeneous on that span and `u : ℂ → ℂ^ι` is holomorphic, then
  `z ↦ Λ(P.chartNumerator (u z) (compactRestriction f))` is holomorphic.
- `differentiable_conj_conj`: if `f` is entire, so is `z ↦ conj(f(z̄))`.
- `eq_zero_of_mul_eq_zero_on`: let `f`, `g` be entire with `f` not identically zero. If
  `f g = 0` on a nonempty open set, then `g = 0`.
- `eq_zero_of_prod_mul_eq_zero_on`: the same with `f` replaced by a finite product
  `∏_{i ∈ T} f_i` of entire functions, each not identically zero.

## Proof

Compactness of `K` is `MatrixPolarCompact.isCompact_unitarySubgroup` (module
`Langlands.Group.ClosedPolarCompact`) for the identity embedding.

For `exists_slice_expansion`, the right translates `R(k)u`, `k ∈ K`, span a finite-dimensional
space `W` because `u` is `K`-finite. `RealLeviProducts.exists_interp` gives finitely many points `x_g`
and functions `f_g ∈ W` with `w = ∑_g w(x_g) f_g` for every `w ∈ W`. Since
`slice B s u k = slice B s (R(k)u) 1`, the expansion of `R(k)u` gives the claim with
`e_g = slice B s f_g 1`. In `continuous_slice_pairing` the pairing becomes the finite sum
`∑_{g,g'} conj(u(x_g k)) v(x'_{g'} k) H(e_g, e'_{g'})`, and `u` and `v` are continuous. It is
then integrable on the compact `K`.

For `exists_chartNumerator_expansion`, `MeromorphicFamily.exists_finiteDimensional_chartNumerator_range`
(module `CompactFamilyRange`) puts all numerator charts at `compactRestriction f` in a
finite-dimensional space. Hence their span is finite dimensional. It is moved, by uncurrying,
to a space of functions on `K × M'`, where `RealLeviProducts.exists_interp` gives interpolation
points and functions in the space, transported back to charts as the `E_g`. In `differentiable_linearOn_chartNumerator`, `linearOn_sum` writes the
function as `∑_g P.chartNumerator (u z) (compactRestriction f) k_g m_g · Λ(E_g)`. Each
coefficient is holomorphic by `chartNumerator_differentiable`.

`differentiable_conj_conj` is `DifferentiableAt.conj_conj`. In `eq_zero_of_mul_eq_zero_on`,
the entire function `f g` vanishes near a point of the open set, hence everywhere by the identity
theorem (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`). If `g(z) ≠ 0`, then
`g ≠ 0` near `z`, so `f = 0` near `z`, hence everywhere, a contradiction. The product version is
an induction over subsets of `T`: the factors are removed one at a time.
