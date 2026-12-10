# Weyl symmetry of the relative transform

The module `Langlands.Global.AdelicRelativeSpectralTransformWeylSymmetry` proves that the
relative transform of a Weyl-compatible family is determined by any one of its components
when the parabolics are pairwise associate. This is the symmetry behind Getz–Hahn 2024, §10.5
and Arthur 2005, §7: for associate `P` and `P'` the wave packets of `P` and of `P'` built from
Weyl-related data coincide.

Notation follows `Langlands.Global.AdelicRelativeSpectralTransformStatement`. `(P i)_{i ∈ I}` is
a finite family of standard parabolics, `T i i'` enumerates `Ω(P i, P i')`,
`n_i = ∑ i', |Ω(P i, P i')|`, `dλ = κ • spectralMeasure (m i)` on the relative parameters
`(𝔞_{M i}^G)^*` in the coordinates `er i`, and `Φ` ranges over the Weyl-compatible families
`relativeSymmetricFamilySpace`. For a smooth compactly supported family with
`Φ_i(λ) = ∑ j, c i j(λ) • v i j` and Eisenstein continuations `E i j` of the `v i j`, the
relative transform is
`θ = relativeTransformSum er nP κ c E = ∑ i, n_i⁻¹ ∫ ∑ j, c i j(λ) E_{ij}(i er_i(λ)) dλ`.

## One parabolic

- `relativeTransformTerm er κ c E g = ∫ ∑ j, c j(λ) E_j(i er(λ))(g) dλ` is the integral of a
  single parabolic. `relativeTransformSum_eq_sum_term` writes `relativeTransformSum` as
  `∑ i, n_i⁻¹ relativeTransformTerm`, and `relativeTransformSum_unit` identifies the transform
  of a family indexed by `Unit` with `N⁻¹ relativeTransformTerm`.
- `relativeSingleFamily i hc hν Φ` is the family indexed by `Unit` on the single parabolic
  `P i` whose component is `Φ_i`, viewed in `L²` for a measure `(N⁻¹ κ) λ = c (n_i⁻¹ κ) λ`
  (used with `N = |Ω(P i, P i)|`) through `lpRescale`
  (module `AdelicRelativeSpectralTransformRescale`). `inner_relativeSingleFamily` says that
  its inner products are `c.toReal ⟪Φ₁ i, Φ₂ i⟫`.
- `relativeSingleFamily_mem`: this family is Weyl-compatible for the Weyl elements of
  `Ω(P i, P i)`, by the Weyl compatibility of `Φ` for the pairs `(i, i)`.
- `relativeSingleFamily_isRelativeSmoothCompactFamily`: it is smooth and compactly supported,
  with the coefficients `c i` and vectors `v i` of the `i`-th component.

## Gram identities for one parabolic

`relativeTransformSum_gram_unit` is `relativeTransformSum_gram` (module
`AdelicRelativeSpectralTransformSum`) for the single-parabolic families: the index type is
`Unit`, with parabolic `P i` and Weyl elements `Ω(P i, P i)`. All hypotheses of the
`I`-indexed data restrict to this case.

`relativeTransformSum_gram_single`: the function
`θ_i = |Ω(P i, P i)|⁻¹ ∫ ∑ j, c i j(λ) E_{ij}(i er_i(λ)) dλ` on `[G]` is square integrable,
and `∫_{[G]} conj θ₁_i θ₂_i = (n_i / |Ω(P i, P i)|) ⟪Φ₁ i, Φ₂ i⟫`. The proof applies
`relativeTransformSum_gram_unit` with `c = n_i |Ω(P i, P i)|⁻¹` and rewrites the factor
`c.toReal`.

## Weyl symmetry

`relativeTransformSum_ae_eq_single`: if `Ω(P i, P i')` is nonempty for all `i, i'`, then
`θ = θ_i` almost everywhere on `[G]` for every `i`.

Proof. Put `q_j = |Ω(P j, P j)| / n_j > 0`. Then `θ = ∑ q_j θ_j` pointwise, by
`relativeTransformSum_eq_sum_term`. Also `∑ q_j = 1`: for associate parabolics
`|Ω(P j, P j)| = |Ω(P i, P j)| = |Ω(P j, P i)|` (`card_eq_card_of_weylConjugation`,
`card_swap`), and `∑ j, n_j⁻¹ |Ω(P j, P i)| = 1` (`sum_inv_card_mul_card_eq_one`). The Gram
identities give
`∫ |θ|² = ⟪Φ, Φ⟫ = ∑ j, ⟪Φ_j, Φ_j⟫ = ∑ j, q_j ∫ |θ_j|²`
(`relativeTransformSum_gram` and `relativeTransformSum_gram_single`). The variance identity
`ae_eq_of_integral_mul_conj_sum_eq` (module `AdelicRelativeSpectralTransformRescale`) then
gives `θ = θ_i` almost everywhere.

`integral_relativeTransformSum_eq_single`: under the same hypothesis,
`∫_{[G]} conj θ₁ θ₂ = (n_i / |Ω(P i, P i)|) ⟪Φ₁ i, Φ₂ i⟫` for every `i`. The integrand agrees
almost everywhere with `conj θ₁_i θ₂_i`, and `relativeTransformSum_gram_single` applies.
