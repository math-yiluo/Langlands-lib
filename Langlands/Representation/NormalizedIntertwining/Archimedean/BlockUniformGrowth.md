# Uniform moderate growth of irreducible admissible blocks

The declarations are in `Langlands.NormalizedIntertwining.Archimedean.BlockUniformGrowth`, module
`Langlands.Representation.NormalizedIntertwining.Archimedean.BlockUniformGrowth`.

## Setting

`F` is `ℝ` or `ℂ` (an `RCLike` field), `G = GL_n(F)` is `Langlands.GeneralLinear n F` and
`K = unitaryCompact F n` its unitary subgroup. `π : Block F n` is a block of functions on `G`
(module `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`): a space of smooth
functions of moderate growth, stable under right translation and right derivatives, with its
`K`-finite part `π.KFinite`, the `K`-action `π.gkRep` and the `𝔤`-action `π.gkLie`.
`iteratedRightDerivative F Xs f` is the iterated right derivative of `f` along the list `Xs` of
matrices, and `unitHeight g = max 1 (max ‖g‖ ‖g⁻¹‖)`.

## Declarations

Frame and trace form:

- `sum_bilinear_frame_comp`: let `B` be a symmetric real bilinear form on a real vector space
  `L` and `e : ι → L` a finite family with `∑ c, B Y (e c) • e c = Y` for all `Y` (a Parseval
  frame for `B`). If `Φ` and `Ψ` are linear with `B (Φ Y) Z = B Y (Ψ Z)` and `Φ ∘ Ψ = id`, then
  `∑ b, β (Φ (e b)) (Φ (e b)) = ∑ b, β (e b) (e b)` for every real bilinear map `β`.
- `frame`: the real family of matrices `E_pq` and `I • E_pq` (`p, q < n`), where `E_pq` is the
  matrix unit and `I` is `RCLike.I` (for `F = ℝ`, `I = 0`). `frameDir` is the same family indexed
  by `Fin (frameCard n)`.
- `traceForm Y Z = Re tr(Y Zᴴ)`, a symmetric real bilinear form (`traceForm_comm`), with
  `sum_traceForm_frame_smul` and `sum_traceForm_frameDir_smul` (the frame reconstructs every
  matrix from its trace-form coefficients) and `span_frameDir` (the frame spans `𝔤𝔩_n(F)` over
  `ℝ`).
- `conjMap a b`: the real-linear map `Y ↦ a Y b`; `traceForm_conj` (for `g ∈ K`, conjugation by
  `g` is adjoint to conjugation by `g⁻¹` for the trace form) and `conjMap_conjMap`.

Frame Laplacian on functions:

- `derivativePair hh`: for a smooth function `h`, the real bilinear map `(Y, Z) ↦ R(Y) R(Z) h`.
- `sum_rightDerivative_conj`: for `g ∈ K`,
  `∑ i, R(g X_i g⁻¹) R(g X_i g⁻¹) h = ∑ i, R(X_i) R(X_i) h`, where `X_i = frameDir i`.
- `rightTranslation_squareSum`: right translation by `g ∈ K` commutes with `∑ i, R(X_i)²` on
  smooth functions.

Frame Laplacian on a block:

- `blockDerivative π`: the real-linear map `Y ↦ π.gkLie (1 ⊗ Y)`, with
  `blockDerivative_apply_coe` (it is the right derivative along `Y`) and
  `coe_prod_map_blockDerivative` (a product of these operators along a list `Xs` is
  `iteratedRightDerivative F Xs`).
- `blockLaplacian π = ∑ i, blockDerivative π (frameDir i) ^ 2`, with `blockLaplacian_apply_coe`
  and `blockLaplacian_comm` (it commutes with `π.gkRep k` for every `k ∈ K`).
- `exists_monic_blockLaplacian`: if `π` is irreducible admissible, every `K`-finite `f` is killed
  by `p(blockLaplacian π)` for some monic complex polynomial `p`.
- `HasWordGrowth N f`: for every list `Xs` there is `C ≥ 0` with
  `‖iteratedRightDerivative F Xs f g‖ ≤ C * unitHeight g ^ N` for all `g ∈ G`.
- `exists_hasWordGrowth`: if `π` is irreducible admissible, each `K`-finite `f` has
  `HasWordGrowth k f` for some `k`.
- `wordGrowthSubmodule π N`: the `K`-finite functions with `HasWordGrowth N`, a complex
  subspace, stable under `π.gkRep` (`wordGrowthSubmodule_rep`) and `π.gkLie`
  (`wordGrowthSubmodule_lie`).
- `exists_uniform_hasWordGrowth` (main result): if `π.IsIrreducibleAdmissible`, there is one
  `N` with `HasWordGrowth N f` for every `f ∈ π.KFinite`.

## Proof

1. *The frame Laplacian commutes with `K`.* `frameDir` is a Parseval frame for the trace form:
   `Y = ∑ i, traceForm Y X_i • X_i`, because the trace-form coefficients of `Y` on `E_pq` and
   `I • E_pq` are `Re Y_pq` and `Im Y_pq`. For `g ∈ K` (a unitary matrix, so `g⁻¹ = gᴴ`), the map
   `Φ = Ad(g)` has the right inverse `Ψ = Ad(g⁻¹)`, and `Re tr(g Y g⁻¹ Zᴴ) = Re tr(Y (g⁻¹ Z g)ᴴ)`,
   so `Ψ` is the trace-form adjoint of `Φ`. Expanding `Y` and `Z` in the frame writes a real
   bilinear map `β(Y, Z)` as `∑ c d, B(Y, X_c) B(Z, X_d) β(X_c, X_d)`; with
   `∑ b, B(Φ X_b, X_c) B(Φ X_b, X_d) = B(X_c, X_d)` this gives `sum_bilinear_frame_comp`. Applied
   to `β = derivativePair`, it shows that `∑ i, R(g X_i g⁻¹)² h = ∑ i, R(X_i)² h`. Together with
   `R(k) R(X) h = R(k X k⁻¹) R(k) h` (`rightTranslation_rightDerivative`), right translation by
   `g ∈ K` commutes with `∑ i, R(X_i)²`.
2. *Polynomial annihilation.* Since `blockLaplacian π` commutes with the `K`-action and `π` is
   admissible, `exists_finiteDimensional_stable_of_admissible` (module
   `Langlands.Representation.Archimedean.AdmissibleStableFinite`) places each `f` in a
   finite-dimensional subspace `U` stable under `blockLaplacian π`. The characteristic polynomial
   of its restriction to `U` gives a monic `p` with `p(blockLaplacian π) f = 0`
   (`Langlands.Automorphic.UniformGrowthReduction.exists_monic_aeval_eq_zero`).
3. *All derivatives of one function.* `Block.moderateGrowth` gives `C₀` and `k` with
   `‖f g‖ ≤ C₀ unitHeight(g)^k`. `exists_local_wordBound` (module
   `Langlands.Geometry.Manifold.SquareSumWordBound`), applied to the frame, to
   `blockDerivative π`, to the inclusion of `π.KFinite` into functions and to `p`, gives for each
   list `Xs` a compact `K' ⊆ G` and `C ≥ 0` with
   `‖iteratedRightDerivative F Xs f x‖ ≤ C · sup_{g ∈ K'} ‖f (x g)‖`. On `K'` the height is bounded
   by some `S`, and `unitHeight (x g) ≤ unitHeight x · unitHeight g` (`unitHeight_mul_le`), so the
   right side is at most `C |C₀| |S|^k unitHeight(x)^k`.
4. *All functions.* The functions with `HasWordGrowth N` form a subspace of `π.KFinite`. It is
   `K`-stable: by `iteratedRightDerivative_rightTranslation`, the derivatives of `R(g) f` along
   `Xs` are those of `f` along the conjugated list, evaluated at `x g`, and `unitHeight` is
   submultiplicative. It is `𝔤`-stable: `π.gkLie (z ⊗ Y)` is `z` times the right derivative along
   `Y`, and `iteratedRightDerivative_append` turns derivatives of `R(Y) f` into derivatives of `f`
   along the extended list. Pick a nonzero `f₀` (the module is nontrivial) and its exponent `N`
   from step 3. The subspace for `N` is a nonzero `(𝔤, K)`-submodule, so by irreducibility it is
   all of `π.KFinite`.

## Origin

The result is the uniform moderate growth of the `K`-finite vectors of an irreducible admissible
`(𝔤, K)`-module realized by functions of moderate growth: all derivatives of all `K`-finite
vectors grow with one exponent. The argument (a `K`-invariant elliptic Casimir-type operator,
finite-dimensionality from admissibility, elliptic regularity, then irreducibility) is the
standard one of Harish-Chandra's theory of `Z(𝔤)`-finite, `K`-finite functions, as presented in
N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988. The Lean proof is internal to the
Library: it uses the Laplacian `∑ R(X_i)²` of a Parseval frame for the trace form instead of the
Casimir element, which needs only its `K`-invariance and ellipticity, and the Library's interior
estimate `lieGroupEllipticInteriorEstimate` (through `exists_local_wordBound`) in place of
analyticity.
