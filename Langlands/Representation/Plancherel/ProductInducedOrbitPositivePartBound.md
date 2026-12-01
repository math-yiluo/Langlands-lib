# Uniform decay of the positive part of compressed orbit coefficients

Module `Langlands.Representation.Plancherel.ProductInducedOrbitPositivePartBound`. It has
three results, in the namespaces `Langlands.Jacquet` (the first two) and
`Langlands.Plancherel` (the third), and no definitions.

## Results

### `Jacquet.normalized_compression_eigenvalue_pred`

Let `N` be a closed subgroup of `Γ` normalized by `M`, with an Iwahori contraction basis
`(N, M, N̄)`. Let `A` be an admissible smooth representation of `Γ`, `K` a compact open
subgroup, and `z` a central element of `M` that is an Iwahori contraction of `K`. Let `P` be a
predicate on `ℂ` with `P 0`, satisfied by `χ(z)` for every central exponent `χ` of the
normalized Jacquet module of `A` along `N`. Then `P(δ_N(z)^{-1/2} μ)` holds for every
eigenvalue `μ` of the compression by `z` on the `K`-fixed vectors of `A`. Here `δ_N(z)^{-1/2}`
is `HaarModulus.closedInverseHalfCharacter N hN M hMN z`.

### `Jacquet.exists_coefficient_inl_pow_positivePart_decay`

The fiber version. Given `D` and `0 ≤ r₀ < 1`, there are `J`, `K_c` and `0 ≤ r < 1` with the
following property. Let `ρ` be a smooth representation of `G × G` isomorphic to an external
tensor product `σ ⊠ τ`, `H` a compact open subgroup with finite-dimensional fixed vectors in
`σ` and `τ`, `b` an Iwahori contraction of `H`, and `c₀ > 0`. Assume that the compression
eigenvalues of `b` on `σ^H` have modulus at most `c₀`, and those on `τ^H` modulus at most `c₀`,
and at most `c₀ r₀` when their modulus is `< c₀`. Assume `dim ρ^{H × H} ≤ D`. Let `c` be a
linear map to functions on `G` with `c(ρ(x) v)(g) = c(v)(x₂⁻¹ g x₁)`, `F ∈ ρ^{H × H}` and `C`
the compression by `b` in the first factor. If `‖c(Cʲ F)(b^{-k})‖ ≤ M' c₀^{j+k}` for
`j, k < J`, `n ≥ D`, and `s` is a right-finite function on `ℤ` with
`s(k) = (c₀ᵏ)⁻¹ c(Cⁿ F)(b^{-k})` for all natural `k ≥ k₀`, then

`‖positivePart (MonoidHom.id _) s (ofAdd n)‖ ≤ K_c M' c₀ⁿ rⁿ`.

### `Plancherel.exists_unitaryOrbitCoefficient_positivePart_bound` (main result)

The setting is that of the published coherent smooth orbit sections
`productInducedSmoothOrbitSections`, with their action `productInducedSmoothOrbitRepresentation`
of `G × G` and their coefficient map `unitaryOrbitCoefficientMap` on the discrete-series orbit
of `π`. Assume:

- `P \ G` and the orbit are compact, and compact open subgroups of `M` are cofinal;
- `H` is a compact open subgroup of `G` and `b` an Iwahori contraction of `H`; no relation
  between `H` and the compact subgroup `K` of the compact picture is assumed;
- `c₀ > 0` and `0 ≤ θ < 1`. At every representative `A` of the unitary orbit, every eigenvalue
  of the compression by `b` on `(I_P^G A)^H` has modulus at most `c₀`. Every eigenvalue on
  `(I_P^G A^∨)^H` has modulus at most `c₀`, and at most `c₀ θ` when its modulus is `< c₀`;
- `q` is a section fixed by `H` in both factors, and `C₁` is the compression by `b` in the
  first factor.

Then there are `N₀`, `B` and `0 ≤ r < 1` such that for every orbit point `ω` and every
`n ≥ N₀`, every right-finite function `s` on `ℤ` with
`s(k) = (c₀ᵏ)⁻¹ E(C₁ⁿ q)_ω(b^{-k})` for all natural `k ≥ k₀` satisfies

`‖positivePart (MonoidHom.id _) s (ofAdd n)‖ ≤ B c₀ⁿ rⁿ`.

Here `E(·)_ω` is `unitaryOrbitCoefficientMap`.

## Proofs

`normalized_compression_eigenvalue_pred`. If `μ = 0`, the claim is `P 0`. Otherwise let `x` be
an eigenvector. Its image `y` in the Jacquet module along `N` is nonzero
(`jacquet_mk_ne_zero_of_compression_eigenvector`), and the image of `A(z) x` is `μ y`
(`mk_compressedAction_of_iwahoriContraction`). In the normalized Jacquet module, which is
admissible (`isAdmissible_normalizedJacquetFunctor_obj_of_iwahoriContraction`), `y` is therefore
an eigenvector of `z` with eigenvalue `δ_N(z)^{-1/2} μ`. By
`exists_centralExponent_of_generalized_eigenvector` this eigenvalue is `χ(z)` for a central
exponent `χ`, and `P(χ(z))` holds by hypothesis.

`exists_coefficient_inl_pow_positivePart_decay`. On `W = ρ^{H × H}` let `T₁` and `T₂` be the
compressions by `(b, 1)` and `(1, b)`, and `ℓ(Y) = c(Y)(1)`. Then
`ℓ(T₂ᵏ T₁ʲ F) = c(Cʲ F)(b^{-k})` (`coefficient_compressedAction_inr_pow` and
`compressedAction_prod_inl_pow_coe`). An eigenvector of `T₁` (resp. `T₂`) gives an eigenvalue of
the compression on `σ^H` (resp. `τ^H`) (`hasEigenvalue_of_tensorEquiv_inl`,
`hasEigenvalue_of_tensorEquiv_inr`), so `T₁` and `T₂` satisfy the eigenvalue hypotheses of
`exists_positivePart_pow_decay` (module `SpectralPositivePartDecay`), which gives the bound.

`exists_unitaryOrbitCoefficient_positivePart_bound`.

1. Each `I_P^G A` and `I_P^G A^∨` is admissible (`normalizedInductionFunctor_obj_isAdmissible`,
   `SmoothRep.isAdmissible_contragredient_iff`).
2. Dimension bound. Put `H' = H ∩ K`, which is a compact open subgroup contained in `K`. Let
   `D` be the dimension of the fixed vectors of `H' × H'` in the compact picture. By
   `finrank_fixedVectors_fiber_le`, the `H' × H'`-fixed vectors of every fiber have dimension
   at most `D`. They contain the `H × H`-fixed vectors, so these have dimension at most `D` as
   well. `J`, `K_c`, `r` come from `exists_coefficient_inl_pow_positivePart_decay D` with
   `r₀ = θ`.
3. Window bound. For each of the finitely many pairs `j, k < J`, the function
   `ω ↦ ‖E(C₁ʲ q)_ω(b^{-k})‖` is continuous (`continuous_unitaryOrbitCoefficient`), so it is
   bounded on the compact orbit by some `B_{jk}`. Put `M' = ∑_{j,k<J} |B_{jk}| / c₀^{j+k}`,
   `N₀ = D` and `B = K_c M'`.
4. At an orbit point choose a representative `A`
   (`unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective`). The value of `q` at `A` is
   fixed by `H × H`. The coefficient at `ω` is the fiber coefficient of the value at `A`
   (`unitaryOrbitCoefficientMap_representative`), and section compression goes to fiber
   compression under evaluation at `A` (`compressedAction_pow_natural_map`,
   `sectionEvalFirst`). The fiber result, applied to the published isomorphism
   `normalizedProductInductionTensorEquiv` with the coefficient map of the fiber
   (`unitaryOrbitRepresentativeCoefficientMap_action`), gives the bound.

## Provenance

Internal. This is the form, uniform over the compact orbit, of a spectral substitute for the
estimate (4) in the proof of Proposition VI.4.1 of J.-L. Waldspurger, La formule de
Plancherel pour les groupes p-adiques, d'après Harish-Chandra, J. Inst. Math. Jussieu 2
(2003), 235–333, p. 308. Compression eigenvalues are controlled by the central exponents of the
normalized Jacquet module, as in the asymptotics of coefficients recalled in §I.4 (Théorème
I.4.1 and Proposition I.4.3, p. 245). The module `ProductInducedOrbitCompressionBound` proves
the strict analogue of the main result, in which all compression eigenvalues have modulus at
most `c₀ θ`.
