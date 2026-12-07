# The compact pairing of block inductions

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.CompactPairing`.

Fix `F` with `RCLike F`, a block shape `B` of `N`, blocks `π`, `K = unitaryCompact F N`, a
sesquilinear form `H` on functions on the block Levi, and a Haar measure `μ` on `K` (for a
measurable structure that is the Borel one). For `K`-finite `f ∈ I(π, s)` and
`g ∈ I(π, s')` the compact pairing is `∫_K H(f(k), g(k)) dμ(k)`, where `f(k)` is the slice
`slice B s f k` of `f` at `k`. When `H` is Hermitian, positive semidefinite, and positive
definite on the tensor product `kFiniteLeviProduct π` of the `(𝔤, K)`-modules of the blocks
(as the forms of `exists_leviForm` in the module `Archimedean.LeviTensorForm` are), the pairing
is positive definite, and on any finite-dimensional space of `K`-finite vectors each point
value of the slices is bounded by it.

## Definitions

- `compactSpace_unitaryCompact_rclike`: the instance that `K` is compact, for every `F` with
  `RCLike F`.
- `sliceAtOne B s`: the slice at the identity, `f ↦ slice B s f 1`, as a linear map.
- `pairingCore H … μ V`: the compact pairing on a subspace `V` of `I(π, s)_K`, as an inner
  product core.

## Main results

- `isCompact_unitaryCompact_set`: `K` is a compact subset of `GL_N(F)`.
- `slice_eq_sliceAtOne`: `f(k)` is the slice at the identity of the right translate of `f`
  by `k`.
- `finiteDimensional_span_slices`: the slices `f(k)`, `k ∈ K`, of a `K`-finite vector span a
  finite-dimensional space.
- `exists_slice_interp`: there are finitely many points `x_j` of the block Levi and functions
  `b_j` with `f(k) = ∑_j f(k)(x_j) b_j` for every `k`.
- `continuous_slice_apply`: `k ↦ f(k)(m)` is continuous.
- `continuous_pairing_integrand`, `integrable_pairing_integrand`: `k ↦ H(f(k), g(k))` is
  continuous, hence integrable.
- `pairing_self_re_pos`: if `H` is Hermitian, positive semidefinite, and positive definite on
  `kFiniteLeviProduct π`, then `0 < Re ∫_K H(f(k), f(k)) dμ` for every nonzero
  `f ∈ I(π, s)_K`.
- `exists_sq_le_core`: on a finite-dimensional complex space with an inner product core, every
  linear functional `ℓ` satisfies `|ℓ x|² ≤ C Re ⟨x, x⟩` for some `C`.
- `exists_sq_le_pairing`: under the hypotheses of `pairing_self_re_pos`, for a
  finite-dimensional subspace `V` of `I(π, s)_K`, `k₀ ∈ K` and a point `m₀` of the block Levi,
  there is `C` with `|f(k₀)(m₀)|² ≤ C Re ∫_K H(f(k), f(k)) dμ` for all `f ∈ V`.

## Proofs

*Continuity.* A `K`-finite vector has finitely many independent right translates, so its slices
lie in a finite-dimensional space of functions on the block Levi, which has an interpolation
formula (`Langlands.Archimedean.RealLeviProducts.exists_interp`). Then `H(f(k), g(k))` is a
finite sum of products of `conj f(k)(x_j)`, `g(k)(x'_l)` and constants `H(b_j, b'_l)`. Each
coordinate `k ↦ f(k)(m) = χ_s(m)⁻¹ f(m k)` is continuous because `f` is smooth.

*Positivity.* If `f ≠ 0`, its compact picture is nonzero (`compactRestriction_injective`),
so `f(k₀) ≠ 0` for some `k₀`. Since `f(k₀) ∈ kFiniteLeviProduct π`
(`slice_mem_kFiniteLeviProduct`), `Re H(f(k₀), f(k₀)) > 0`. The integrand
`k ↦ Re H(f(k), f(k))` is continuous and nonnegative and positive on an open neighbourhood of
`k₀`, which has positive Haar measure.

*The bound.* The pairing is an inner product core on `V`. With the induced norm, `V` is a
finite-dimensional normed space, so the linear functional `f ↦ f(k₀)(m₀)` is bounded:
`|f(k₀)(m₀)| ≤ ‖ℓ‖ ‖f‖` with `‖f‖² = Re ∫_K H(f(k), f(k)) dμ`. The abstract statement
`exists_sq_le_core` is proved on a type without other topology and then applied to `V`.

## Origin

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1 (4), printed p. 607: the Hermitian pairing of induced representations by
  integration over `K` of the forms on the inducing data.
- The positivity of the pairing on `K`-finite vectors and the pointwise bound on
  finite-dimensional spaces are internal to the Library.
