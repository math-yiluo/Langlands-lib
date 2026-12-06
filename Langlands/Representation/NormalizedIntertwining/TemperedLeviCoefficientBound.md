# Coefficients of tempered blocks on the block Levi subgroup

This module, in the namespace `Langlands.NormalizedIntertwining.TemperedStrict`, bounds the
coefficients of a tensor product of tempered representations of the diagonal blocks of a block
Levi subgroup `M = GL_{n_1} × ⋯ × GL_{n_m} ⊆ GL_N(F)`, `F` a `p`-adic field, by a product of
block majorants. As in `Langlands.Representation.Exponents.TemperedIwasawaCoefficientBound`, the
field carries the topology, valuative relation and local-field structure of its canonical
topological data as local instances, and `ϖ` is any unit of order one.

## Definitions

- `blockMajorant F hϖ ε n g` is `1` for `n = 0` and, for `n = m + 1`,
  `q ^ (-(1/2 - ε) · degree μ)`, where `μ = iwasawaExponent hϖ g` is the exponent of the Iwasawa
  decomposition `g = u ϖ^μ k` and `degree μ = ∑_{a<b} (μ_a - μ_b)`. For `0 ≤ ε ≤ 1/2` this is
  `δ_B(ϖ^μ)^{1/2 - ε}`, with `δ_B` the modulus of the upper Borel subgroup.
- `leviMajorant F hϖ ε B x = ∏_i blockMajorant F hϖ ε n_i (x_i)` for `x ∈ M` with diagonal
  blocks `x_i` (read off through `B.leviEquiv`).

Both are nonnegative (`blockMajorant_nonneg`, `leviMajorant_nonneg`).

## Results

```text
theorem exists_coefficient_le_blockMajorant {n : ℕ} (hn : 0 < n)
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) V)
    (htemp : F.canonicalTopologicalData.IsTempered ρ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (v : V) (ℓ : SmoothDual ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g, ‖ℓ.1 (ρ g v)‖ ≤ C * blockMajorant F hϖ ε n g

theorem exists_coefficient_le_leviMajorant (π : Blocks F.canonicalTopologicalData B)
    (htemp : ∀ i, F.canonicalTopologicalData.IsTempered (π i).representation)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (v : embeddedInducing F.canonicalTopologicalData B π 0)
    (ℓ : SmoothDual (embeddedInducing F.canonicalTopologicalData B π 0).representation) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : B.leviSubgroup F.Carrier,
      ‖ℓ.val ((embeddedInducing F.canonicalTopologicalData B π 0).representation x v)‖ ≤
        C * leviMajorant F hϖ ε B x
```

`embeddedInducing … B π 0` is the representation `π_1 ⊗ ⋯ ⊗ π_m` of `M` (the inducing data of
the standard intertwining operators at the parameter `s = 0`). The helper
`twistedBlocks_zero_representation` records that at `s = 0` the twisted blocks act as the
blocks themselves.

## Proof

1. **One block.** `exists_coefficient_le_blockMajorant` is
   `TemperedIwasawaBound.exists_coefficient_le` for `n = m + 1`; the case `n = 0` is excluded
   by `hn`.
2. **Generators.** The functions on `∏_i GL_{n_i}(F)` bounded by a constant times
   `∏_i blockMajorant(g_i)` form a complex subspace `S`. Each product coefficient
   `g ↦ ∏_i ℓ_i(ρ_i(g_i) v_i)` lies in `S`, with constant the product of the constants of
   step 1 (each block size is positive, `B.positive`).
3. **Tensor coefficients.** The blocks are admissible (tempered representations are
   admissible) and `GL_{n_i}(F)` has a cofinal family of compact open subgroups
   (`compactOpen_cofinal`). So `GodementJacquet.matrixCoefficient_external_mem_product_span`
   puts every smooth coefficient of the external tensor product in the span of the product
   coefficients, hence in `S`. The coefficient `x ↦ ℓ(π(x) v)` of `embeddedInducing … B π 0`
   is the coefficient of the external tensor product composed with the continuous isomorphism
   `M ≅ ∏_i GL_{n_i}(F)`, and `ℓ` stays smooth under this transport
   (`isSmoothVector_dual_comp_continuousMulEquiv_iff`). Replacing the constant `C₀` by
   `max C₀ 1` makes it positive.

## Relation to the literature

This is the bound on Levi coefficients used to dominate intertwining integrals of representations
induced from tempered data: a matrix coefficient of a tempered representation of `M` is
dominated by `δ_{B_M}^{1/2 - ε}` of the Iwasawa torus part, block by block; compare
Harish-Chandra's estimate of tempered coefficients by `Ξ^M` and its use in the convergence of
intertwining integrals (Waldspurger, *La formule de Plancherel pour les groupes `p`-adiques*,
Proposition IV.2.1). Here the majorant is the pointwise one of the module
`Langlands.Representation.Exponents.TemperedIwasawaCoefficientBound`, not `Ξ^M`.

## Dependencies

Imports: `Langlands.Representation.Exponents.TemperedIwasawaCoefficientBound` (step 1),
`Langlands.Representation.GodementJacquet.TensorCoefficients` (step 3),
`Langlands.Representation.NormalizedIntertwining.Basic` (`embeddedInducing`, `twistedBlocks`),
`Langlands.Representation.Category.Contragredient` and
`Langlands.Representation.Smooth.Transfer.GroupEquivalence` (transport of smooth vectors of the
dual along `M ≅ ∏_i GL_{n_i}(F)`).
