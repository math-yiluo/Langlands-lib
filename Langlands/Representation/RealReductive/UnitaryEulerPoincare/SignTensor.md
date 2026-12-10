# The tensor model of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` of highest weight `(κ, -w₀κ)`

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignTensor` constructs, for
`n = m + 1` and decreasing `κ`, an irreducible representation of
`HarrisUnitaryLieAlgebra (m + 1) Bool = 𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` of highest weight
`fun b => baseChangeWeight κ (!b)`, i.e. `κ` on the holomorphic factor `false` and `-w₀κ` on the
antiholomorphic factor `true`, on the space `ℂ^d ⊗ ℂ^d` of functions on `Fin d × Fin d`, where
`d = modelDim κ`. It also collects the Kronecker-product facts used for the sign.

## Kronecker products

- `sub_kronecker_complex`, `kronecker_sub_complex`, `kronecker_sum_commutator`: bilinearity and the
  commutator `[A ⊗ 1 + 1 ⊗ B, A' ⊗ 1 + 1 ⊗ B'] = [A, A'] ⊗ 1 + 1 ⊗ [B, B']`.
- `kronVec u v` (the pure tensor `u ⊗ v`), `kronecker_mulVec_kronVec`:
  `(A ⊗ B)(u ⊗ v) = Au ⊗ Bv`, and `kronVec_smul_left`, `kronVec_smul_right`, `kronVec_ne_zero`.
- `kronLeft`, `kronRight`: `A ↦ A ⊗ 1` and `B ↦ 1 ⊗ B` as algebra homomorphisms;
  `eq_top_of_kronecker_mem`: a subalgebra containing all `A ⊗ 1` and all `1 ⊗ B` is everything.
- `swapMatrix`: the flip `P` of the two tensor factors, with `swapMatrix_mul_kronecker`
  (`P (A ⊗ B) = (B ⊗ A) P`), `swapMatrix_mul_swapMatrix` (`P² = 1`) and
  `trace_kronecker_mul_swapMatrix`: `tr((A ⊗ B) P) = tr(AB)`.

## The antidiagonal transpose

- `revMatrix`: the antidiagonal permutation matrix `w` (`w_{ab} = 1` iff `a = rev b`), `w² = 1`.
- `revTranspose Y = w Yᵀ w`, `(w Yᵀ w)_{ab} = Y_{rev b, rev a}`, with additivity, `revTranspose_mul`,
  `neg_revTranspose_commutator` (`Y ↦ -w Yᵀ w` is a Lie algebra homomorphism, the differential of
  `g ↦ w (gᵀ)⁻¹ w`) and `blockTriangular_neg_revTranspose` (it preserves upper triangular matrices).

## The tensor model

- `tensorLieMatrix κ Y = ρ_κ(Y_false) ⊗ 1 + 1 ⊗ ρ_κ(-w Y_trueᵀ w)`, with `ρ_κ = modelLieMatrix κ`
  (module `SignModel`); `tensorLie κ` is the resulting Lie algebra homomorphism
  (`tensorLie_apply`).
- `adjoin_range_tensorLieMatrix`: the matrices `tensorLieMatrix κ Y` generate all matrices. By
  `adjoin_range_modelLieMatrix` the images of `ρ_κ ⊗ 1` (take `Y_true = 0`) and of `1 ⊗ ρ_κ` (take
  `Y_false = 0`, `Y_true = -w Zᵀ w`) generate all `A ⊗ 1` and all `1 ⊗ B`; apply
  `eq_top_of_kronecker_mem`.
- `tensorLie_irreducible κ`: hence `tensorLie κ` is irreducible (Burnside,
  `matrix_irreducible_iff_adjoin_eq_top`).
- `tensorVector κ = v_κ ⊗ v_κ` with `v_κ = modelVector κ`; `tensorLie_tensorVector`: an upper
  triangular `Y` acts on it by `∑_k κ_k Y_false,kk + ∑_k κ_k (-Y_true,rev k rev k)`.
- `tensorLie_highestWeight κ hκ`: `tensorLie κ` has highest weight
  `fun b => baseChangeWeight κ (!b)` (`IsHarrisUnitaryHighestWeight`).

## Sources

The decomposition `F(g) ≅ ξ_κ(g) ⊗ ξ_κ^∨(ḡ)` of the irreducible representation of the real group
`GL_n(ℂ)` with highest weight `(κ, -w₀κ)` is the item *(0)* of the derivation in the Markdown page of
`UnitaryEulerPoincareAssociationStatement`. The trace identity `tr((A ⊗ B) P) = tr(AB)` is the
computation of Clozel–Labesse, *Orbital integrals and distributions*, in *On Certain
L-Functions*, Clay Math. Proc. 13 (2011), §5, printed pp. 113–114.
