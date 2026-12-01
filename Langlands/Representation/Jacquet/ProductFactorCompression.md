# Compression on the two factors of a representation of a product group

Module `Langlands.Representation.Jacquet.ProductFactorCompression`, namespace
`Langlands.Jacquet`. The module adds two definitions, `firstSlice` and
`secondSlice`, and the auxiliary linear maps `fixedVectorsTensorEquivMap`,
`fixedVectorsRestrictMap` and `fixedVectorsRestrictInvMap`. It supplies the
linear algebra used to bound coefficients of wave packets by compression
eigenvalues.

Notation: `G` is a topological group. `ρ` is a smooth complex representation of
`G × G`. `H` is a compact open subgroup of `G`. `C_K(g)` is the published
`compressedAction` on `K`-fixed vectors: act by `g`, then average over `K`.

## Factor compressions

- `isSmooth_comp_inl` and `isSmooth_comp_inr`: the restrictions of `ρ` to the
  two factors are smooth.
- `averageMap_prod_eq_inl` and `averageMap_prod_eq_inr`: averaging over
  `H × H` agrees with averaging over the first copy of `H` on vectors fixed by
  the second copy, and symmetrically. The two orbits are the same finite set.
- `compressedAction_prod_inl_coe` and `compressedAction_prod_inl_pow_coe`: on
  `H × H`-fixed vectors, `C_{H×H}(b, 1)` and its powers agree with the
  first-factor compression `C_H(b)` and its powers. The `inr` versions do the
  same for `(1, b)` and the second factor.
- `coefficient_compressedAction_inr_pow`. Let `b` be an Iwahori contraction for
  `(H, N, M, Nbar)`. Let `c : V → (G → ℂ)` be linear with
  `c(ρ(x) v)(g) = c(v)(x.2⁻¹ g x.1)`. Then for every `H × H`-fixed `Y`,
  `c(C_{H×H}(1, b)^n Y)(1) = c(Y)(b⁻ⁿ)`, the value of `c(Y)` at
  `(b^n)⁻¹ = b⁻ⁿ`. The proof uses
  `C_H(b)^n = C_H(b^n)` (`IsIwahoriContraction.compressedAction_pow`) and
  `map_averageMap_of_forall_eq`. Right `H`-invariance of `c(Y)` comes from the
  first-factor fixedness.

## Eigenvalues through tensor products

- `hasEigenvalue_compressedAction_of_separating`: let a family of intertwiners
  jointly separate vectors. Then an eigenvalue of compression on the source is
  an eigenvalue of compression on the target. This is the naturality
  `compressedAction_natural` applied to an intertwiner that does not kill the
  eigenvector.
- `firstSlice φ` contracts the second tensor factor against a functional `φ`,
  and `secondSlice` contracts the first. `exists_firstSlice_ne_zero` and
  `exists_secondSlice_ne_zero` show that the slices separate the vectors of a
  tensor product over `ℂ`, through the coordinates of
  `TensorProduct.equivFinsuppOfBasisRight` and `TensorProduct.equivFinsuppOfBasisLeft`.
- Let `e` be an equivalence from the external tensor product
  `Induction.BinaryTensor.external σ τ` to `ρ`. Then
  `hasEigenvalue_of_tensorEquiv_inl` states that an eigenvalue of first-factor
  compression `C_K(g)` on `ρ` is an eigenvalue of `C_K(g)` on `σ`.
  `hasEigenvalue_of_tensorEquiv_inr` is the same for the second factor and `τ`.
  `tensorEquiv_symm_apply` records that the inverse of `e` is equivariant.

## Spectral bound from central exponents

`norm_normalized_compression_eigenvalue_le` has the following hypotheses:

- `A` is an admissible smooth representation of `Γ`, with
  `HasIwahoriContractionBasis N M Nbar`.
- `z` is central in `M`, and `z` is an Iwahori contraction for `K`.
- Every central exponent `χ` of the normalized Jacquet module of `A` along `N`
  satisfies `‖χ(z)‖ ≤ r`, where `r ≥ 0`.

The conclusion is that every eigenvalue `μ` of `C_K(z)` on `A^K` satisfies
`‖δ_N^{-1/2}(z) μ‖ ≤ r`, where `δ_N^{-1/2}` is
`HaarModulus.closedInverseHalfCharacter`. The proof follows the published
`norm_normalized_compression_eigenvalue_lt_one` line by line, with the bound `r`
in place of the strict bound `1`. The eigenvalue `μ = 0` satisfies the bound
directly, because `r ≥ 0`. A nonzero eigenvector with nonzero eigenvalue `μ` has
nonzero image in the Jacquet module
(`jacquet_mk_ne_zero_of_compression_eigenvector`). For `μ = 0` this fails: the
compression sends the vector to zero, while `z` acts invertibly on the Jacquet
module, so the image of the vector there is zero. The image is an eigenvector
of `z` with eigenvalue `μ`, hence with eigenvalue `δ_N^{-1/2}(z) μ` for the
normalized action, and `exists_centralExponent_of_generalized_eigenvector`
produces a central exponent with that value at `z`. `norm_normalized_compression_hasEigenvalue_le`
is the same statement for `Module.End.HasEigenvalue`.

## Finite dimension

- `isSmooth_external_of_equiv`: the external tensor product is smooth when it
  is equivalent to the smooth `ρ`.
- `averageMap_external_inl` and `averageMap_external_inr`: averaging the first
  factor of `σ ⊠ τ` over `H` is `rTensor` of averaging over `H` in `σ`, and
  symmetrically. The proof applies `averageMap_commute` to the intertwiners
  `v ↦ v ⊗ w` and `w ↦ v ⊗ w`.
- `fixedVectors_external_le_range`: the `H × H`-fixed vectors of `σ ⊠ τ` lie in
  the image of `σ^H ⊗ τ^H`.
- `finiteDimensional_fixedVectors_of_tensorEquiv`: if `σ^H` and `τ^H` are
  finite-dimensional, then `ρ^{H×H}` is finite-dimensional, of dimension at
  most `dim σ^H · dim τ^H`.
- `fixedVectorsRestrictMap` and `fixedVectorsRestrictInvMap` are injective
  linear maps (`fixedVectorsRestrictMap_injective`,
  `fixedVectorsRestrictInvMap_injective`). They pass between the `T`-fixed
  vectors of `ρ` and the fixed vectors of `T` inside `S` in a representation of
  `S` equivalent to the restriction of `ρ`, for `T ≤ S`.

## Provenance

Internal. These are standard facts on compact averaging, tensor products and
Jacquet modules. They support a proof of the vanishing in Waldspurger (2003),
VI.4.1(i), printed p. 306, that differs from the source's route. The source
splits the truncated radical integral into weak and positive parts. The proof
supported here instead bounds the coefficients of the compressions on both
factors of `I_P^G E ⊗ I_P^G Ě` by the eigenvalues of those compressions.

