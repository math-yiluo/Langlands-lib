# The tensor product `Q₁ ⊗ Q₂^θ` and the map to `C`

`Langlands/Representation/Archimedean/GLPRVTensor.lean` sets up the tensor product of two
modules over `U(𝔤𝔩_n(ℂ))`, the second twisted by `θ`, and a map from it to `C`.

## Definitions and results

- `tensorRepθ Q₁ Q₂` is the representation `Y ↦ Y ⊗ 1 + 1 ⊗ θ(Y)` on `Q₁ ⊗ Q₂`, built from the
  Library's `BGChase.tensorLie`.
  - `tensorθ_isWt`: `x ⊗ y` has weight `μ + ν ∘ rev` when `x` has weight `μ` and `y` has
    weight `ν`.
- `wtSub`, `isWt_of_mem_jointSpace_of_le`: in a module spanned by weight vectors, generalized
  weight vectors are weight vectors.
  - `tensorθ_mem_iSup` shows that `Q₁ ⊗ Q₂^θ` is spanned by weight vectors when `Q₁` and `Q₂`
    satisfy `IsLowestCyclic`.
- `psiMap Φ`: for a module map `Φ : Q₂ → RepMod (homRepθ Q₁ C)`, the linear map
  `Ψ(x ⊗ y) = Φ(y)(x)`.
  - `psiMap_ι_smul`, `psiMap_smul`: `Ψ` is a module map. For `Y` in `𝔤𝔩_n(ℂ)`,
    `Ψ(Yx ⊗ y + x ⊗ θ(Y)y) = Φ(y)(Yx) + (θ(Y)·Φ(y))(x) = Y Φ(y)(x)` since `θ(θ Y) = Y`. The
    general case follows by induction over the enveloping algebra
    (`InfinitesimalCharacter.envInduction`).
- `exists_lowest_tensorθ`: suppose `Q₁` and `Q₂` satisfy `IsLowestCyclic` with generators `g₁`,
  `g₂`, that `C` satisfies `IsLowestCyclic ζ k g`, and that `Φ(g₂)(g₁) ≠ 0`. Then
  `Q₁ ⊗ Q₂^θ` contains a nonzero lowest weight vector of weight `ζ`. This is
  `exists_lowest_of_map` applied to `Ψ`.
