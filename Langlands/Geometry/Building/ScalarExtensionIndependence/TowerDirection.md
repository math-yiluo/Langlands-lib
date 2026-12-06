# Scalar extension directions along a tower of four fields

For a commutative group scheme `S` over a field `ℓ`, a homomorphism `s : S → U` and an
extension `K/ℓ`, `scalarExtensionDirection K s : V(S) → V(U_K)` is the linear map of real
cocharacter spaces induced by `s` and base change of cocharacters (module
`Admissible.ScalarExtension`). This module compares these maps along a tower
`k ⊆ ℓ ⊆ K ⊆ L` for a torus `T` over `k`, using the tower comparisons
`torusTowerIso k ℓ K T : T_K ≅ (T_ℓ)_K` and their coherence `torusTowerIso_coherence`.

## Statements

- `scalarExtensionDirection_tmul`: `scalarExtensionDirection K s (r ⊗ ν) = r ⊗ (ν ≫ s)_K`
  (by definition).
- `baseChange_baseChange_torusTowerIso_inv`: for a cocharacter `m` of `T_ℓ`, base change to `K`,
  followed by `(torusTowerIso k ℓ K T).inv`, base change to `L`,
  `(torusTowerIso k K L T).inv` and `(torusTowerIso k ℓ L T).hom`, is the base change of `m`
  from `ℓ` to `L`.
- `scalarExtensionDirection_tower`: **directions along a tower**: for `s : S → T_ℓ` and
  `w ∈ V(S)`,

  `cocharacterRealCongr (torusTowerIso k ℓ L T)
      ((cocharacterRealCongr (torusTowerIso k K L T)).symm
        (scalarExtensionDirection L (𝟙 T_K)
          ((cocharacterRealCongr (torusTowerIso k ℓ K T)).symm (scalarExtensionDirection K s w))))
    = scalarExtensionDirection L s w`.

  In words: extending from `ℓ` to `K`, carrying to `T_K`, extending from `K` to `L` and carrying
  to `(T_ℓ)_L` is extending from `ℓ` to `L`.
- `scalarExtensionDirection_tower_smul`: the same with scalar factors: if `s' = 𝟙 T_K` and
  `e₁ e₂ = e₃`, the left side with `e₁ •` inside and `e₂ •` in the middle equals
  `e₃ • scalarExtensionDirection L s w`.
- `KPApartmentData.apartmentTransportEquiv_mk_vadd`: the apartment transport along `e` sends a
  translate by the class of `v` to the translate by the class of `cocharacterRealCongr e v`.

## Proofs

For the second statement, the base change of `torusTowerIso k ℓ K T` composed with the tower
comparisons is cancelled by the coherence `torusTowerIso_coherence k ℓ K L T`, and
`cocharacterLattice.baseChange_comp_torusTowerIso` (for `ℓ ⊆ K ⊆ L` and `T_ℓ`) identifies the
two-step base change of `m` with the one-step base change followed by the tower comparison.
The third statement is checked on pure tensors (`TensorProduct.inductionOn`): both sides are
`r ⊗` cocharacters, and the second statement identifies them. The fourth follows by linearity
(`map_smul`, `smul_smul`) and `e₂ e₁ = e₁ e₂`. The last is `apartmentTransportEquiv_vadd` with
`translationSpaceTransportEquiv_mk`.
