# Decay of coefficients under compression on a tensor-product representation

Module `Langlands.Representation.Jacquet.ProductCompressionDecay`, namespace
`Langlands.Jacquet`. The module adds no definitions.

## Result

`exists_coefficient_inl_pow_decay D hθ0 hθ` gives an integer `Q ≥ 1`, depending
only on `D` and `θ < 1`, with the following property. Let the data be:

- `ρ`, a smooth representation of `G × G`, with an equivalence `e` from the
  external tensor product `σ ⊠ τ` of smooth representations of `G`;
- `H`, a compact open subgroup with `σ^H` and `τ^H` finite-dimensional, and
  `dim ρ^{H×H} ≤ D`;
- `b`, an Iwahori contraction for `(H, N, M, Nbar)`, such that every eigenvalue of
  the compressions `C_H(b)` on `σ^H` and on `τ^H` has norm at most `c₀ θ` for some
  `c₀ > 0`;
- `c`, a linear map `V → (G → ℂ)` with `c(ρ(x) v)(g) = c(v)(x.2⁻¹ g x.1)`;
- `F`, an `H × H`-fixed vector.

Write `C₁` for first-factor compression by `b`. Suppose
`‖c(C₁^j F)(b^k)⁻¹‖ ≤ M' c₀^{j+k}` on the window `j, k < Q (D + 1)`. Then, for all
`n`,

`‖c(C₁^n F)(b^n)⁻¹‖ ≤ c₀^{2n} · 4^D M' (1/2)^⌊n/Q⌋ (1/2)^⌊n/Q⌋`.

## Proof

Work in the finite-dimensional space `W = ρ^{H×H}`
(`finiteDimensional_fixedVectors_of_tensorEquiv`). Use the operators
`T₁ = C_{H×H}(b, 1)` and `T₂ = C_{H×H}(1, b)`, and the functional `ℓ(Y) = c(Y)(1)`.

- `coefficient_compressedAction_inr_pow` and `compressedAction_prod_inl_pow_coe`
  give `ℓ(T₂^k T₁^j F) = c(C₁^j F)(b^k)⁻¹`.
- Let `Z` be an eigenvector of `T₁` with eigenvalue `μ`. By
  `compressedAction_prod_inl_coe`, `Z` is an eigenvector of first-factor
  compression with the same eigenvalue. Then `hasEigenvalue_of_tensorEquiv_inl`
  makes `μ` an eigenvalue of `C_H(b)` on `σ`, so `‖μ‖ ≤ c₀ θ`. The same argument
  bounds the eigenvalues of `T₂` through `τ`.

The scaled two-operator bound `exists_pow_decay_two_of_eigenvalue_le_mul` applied
to `T₁, T₂, ℓ, F` gives the conclusion.

## Provenance

Internal. In the application, `ρ` is the product-induced representation
`I_{P×P}^{G×G}(E ⊠ Ě)`, which is equivalent to `I_P^G E ⊠ I_P^G Ě`, and `c` is its
coefficient map. The window bound comes from continuity on a compact orbit. The
eigenvalue bounds come from central exponents of Jacquet modules
(`norm_normalized_compression_hasEigenvalue_le`).
