# Duality of the root characters `ξ_α` and `ξ_{−α}`

For a linear real reductive group `R`, a Lie subalgebra `𝔥` of `𝔤` with `Y† ∈ 𝔥` for every
`Y ∈ 𝔥` (for instance a θ-stable Cartan subalgebra) and an `ℝ`-linear functional `α : 𝔥 → ℂ`,
the module proves

- `cartanRootCharacter_mul_neg`: `ξ_α(h) ξ_{−α}(h) = 1` for every `h` in the Cartan subgroup
  `H = cartanSubgroup 𝔥`;
- `cartanRootCharacter_neg`: `ξ_{−α}(h) = ξ_α(h)⁻¹`.

Here `ξ_α(h) = det(Ad(h)|_{𝔤_α})` is `cartanRootCharacter 𝔥 α h`, the determinant of `Ad(h)` on
the root space `𝔤_α = cartanRootSpace 𝔥 α ⊆ 𝔤_ℂ` (module `InvariantIntegral`). No compactness of
`H` and no assumption that `α` is a root is needed: when `𝔤_α = 0` both sides are determinants on
the zero space. For a root `α` with one-dimensional root space this is the familiar identity
`ξ_{−α} = ξ_α⁻¹` of the characters by which `H` acts on the root spaces of `α` and `−α`.

## Other results

- `det_mul_det_eq_one_of_pairing`: if `B : V × W → K` is a bilinear pairing of
  finite-dimensional vector spaces, nondegenerate on both sides, and `B(f v, g w) = B(v, w)`, then
  `det f · det g = 1`.
- On the trace form `T(A, C) = Tr_{𝔸/ℝ}(L_{AC})` of `𝔤` (`lieAlgebraTraceForm`, module
  `CartanTraceForm`): `T([Y, A], C) = −T(A, [Y, C])` (`lieAlgebraTraceForm_lie_left`), symmetry,
  `Ad(g)`-invariance, and `T(A, A†) > 0` for `A ≠ 0` (`lieAlgebraTraceForm_daggerLie_pos`).
- `complexTraceForm`: the complex bilinear form on `𝔤_ℂ = ℂ ⊗_ℝ 𝔤` obtained from `T` by base
  change, with the same symmetry, invariance and skewness properties.
- `complexDagger`: the real-linear map `τ(a ⊗ X) = ā ⊗ X†` of `𝔤_ℂ`, conjugate-linear over `ℂ`,
  with `τ[U, V] = [τ V, τ U]` (`complexDagger_lie`).
- `exists_eq_one_tmul_add_I_tmul`: every element of `𝔤_ℂ` is `1 ⊗ A + i ⊗ B` with `A, B ∈ 𝔤`.
- `complexTraceForm_complexDagger_re_pos`: `Re T(X, τ X) > 0` for `X ≠ 0`.
- `add_eq_zero_of_complexTraceForm_ne_zero`: root spaces of `α` and `β` are orthogonal for the
  complex trace form unless `α + β = 0`.
- `daggerConjRoot` and `complexDagger_mem_cartanRootSpace`: `τ` maps `𝔤_α` into the root space of
  the functional `Y ↦ −conj(α(Y†))`; `complexDagger_mem_neg_and_ne_zero`: for `0 ≠ X ∈ 𝔤_α`,
  `τ X` lies in `𝔤_{−α}` and `T(X, τ X) ≠ 0`.

## Proof

`det_mul_det_eq_one_of_pairing`: `B` identifies `W` with the dual of `V` (the two injectivity
conditions give equal dimensions). Under this identification `g` becomes the inverse of the dual
map of `f`, so `det f · det g = det(f^*) · det g = 1` by `LinearMap.det_dualMap` and
`LinearMap.det_conj`.

The properties of `T` on `𝔤` come from the trace identity `Tr(L_{xy}) = Tr(L_{yx})` of the
algebra `𝔸` (`regularTrace_mul_swap`); positivity of `T(A, A†)` is the positivity axiom
`dagger_isPositive` of the involution `†` of `R`. They pass to the complex trace form on pure tensors.
Writing `X = 1 ⊗ A + i ⊗ B`, the real part of `T(X, τ X)` is `T(A, A†) + T(B, B†)`, positive
unless `A = B = 0`.

If `X ∈ 𝔤_α`, `Z ∈ 𝔤_β` and `Y ∈ 𝔥`, the skewness `T([1 ⊗ Y, X], Z) = −T(X, [1 ⊗ Y, Z])` gives
`(α(Y) + β(Y)) T(X, Z) = 0`, hence the orthogonality. Applying `τ` to `[1 ⊗ Y†, X] = α(Y†) X`
and using `τ[U, V] = [τ V, τ U]` shows that `τ X` lies in the root space of
`Y ↦ −conj(α(Y†))`. For `X ≠ 0` this root space pairs nontrivially with `𝔤_α` (as
`T(X, τ X) ≠ 0`), so by the orthogonality it is the root space of `−α`.

For `cartanRootCharacter_mul_neg`, let `B` be the restriction of the complex trace form to
`𝔤_α × 𝔤_{−α}`. It is nondegenerate on the left, since a nonzero `v ∈ 𝔤_α` pairs nontrivially with
`τ v ∈ 𝔤_{−α}`, and on the right by the same argument for `−α` together with the symmetry of `T`.
`Ad(h)` preserves `B` (`complexTraceForm_complexAdjoint`), so `det_mul_det_eq_one_of_pairing`
applied to `Ad(h)|_{𝔤_α}` and `Ad(h)|_{𝔤_{−α}}` gives the identity. `cartanRootCharacter_neg`
follows in the group of units `ℂˣ`.
