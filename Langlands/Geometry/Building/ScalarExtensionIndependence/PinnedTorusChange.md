# Changing the torus of the pinned Galois extension

Two Galois-compatible pinnings `Q₁`, `Q₂` over the same finite Galois extension `K/k`, whose
tori both represent the centralizer of the maximal split torus of `B`, have isomorphic tori. This
module shows that the pinned Galois extensions `B.pinnedGaloisBuildingExtension` of `Q₁` and
`Q₂` correspond under the transport of normalized split apartments along this isomorphism, and
collects general lemmas used for it and for `PinningChange`.

## General statements

- `representedTorusIso h₁ h₂ : T₁ ≅ T₂`: for homomorphisms `t₁ : T₁ → G`, `t₂ : T₂ → G` of
  commutative group schemes representing the same subgroup functor, the isomorphism
  `SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy` written additively
  (`CommGroupScheme.isoOfGroupIso`); `representedTorusIso_comp`: it composes with `t₂` to `t₁`.
- `commGroupSchemeGroupIso e`: the isomorphism of underlying group schemes of an isomorphism `e`
  of commutative group schemes.
- `rationalPoints_map_id`: the identity acts trivially on rational points.
- `baseChange_groupHom_comp`, `baseChange_transport_square`: the base change to `K` of a
  factorization `t₁ = φ ≫ t₂`, also as the transport square with the identity of `G_K` used by
  `KPApartmentData.transport`.
- `RootFunctionFamily.galoisAction_transportEquiv_baseChange`: transport of root function
  families along the base change `φ_K` of an isomorphism `φ : T₁ ≅ T₂` (and the identity of
  `G_K`) commutes with the Galois actions of `Aut_k(K)`. This is the naturality of the Galois
  action on characters, `characterLattice.galoisRepresentation_naturality`.
- `cocharacterRealCongr_baseChange_scalarExtensionDirection`:
  `cocharacterRealCongr φ_K (c • scalarExtensionDirection K s w) =
  c • scalarExtensionDirection K (s ≫ φ) w`.
- `scalarExtensionDirection_cocharacterRealCongr`:
  `scalarExtensionDirection K s (cocharacterRealCongr e w) = scalarExtensionDirection K (e ≫ s) w`.
- `torusTowerIso_baseChange_scalarExtensionDirection`: for `k ⊆ ℓ ⊆ K`, `φ : T₁ ≅ T₂` over
  `k` and `s : S → (T₁)_ℓ`, the scaled direction `c • scalarExtensionDirection K s w`, carried
  to `(T₁)_K`, along `φ_K` and back to `((T₂)_ℓ)_K`, is
  `c • scalarExtensionDirection K (s ≫ φ_ℓ) w`. The proof uses `torusTowerIso_hom_naturality`.
- `RootFunctionFamily.galoisAction_transportEquiv_symm_fixed`: a family over `(G_ℓ)_K` fixed by
  `σ ∈ Aut_ℓ(K)` is the tower transport of a family over `G_K` fixed by `σ` regarded over `k`
  (`RootFunctionFamily.galoisAction_tower_fixed_iff`).
- `KPApartmentData.apartmentTransportAffineEquivOfMem_mk_vadd` and
  `IntegerValuationBuildingData.apartmentComparison_mk_vadd`: the comparison of apartment
  classes to separately supplied data, and the apartment comparison of building data, send a
  translate by the class of `v` to the translate by the class of `cocharacterRealCongr e v`
  (their linear part is `translationSpaceTransportEquiv e f h`).

The statements on directions are checked on pure tensors, where they reduce to associativity
and `cocharacterLattice.baseChange_comp`.

## The pinned extensions for two tori

Let `φ = representedTorusIso hj₁ hj₂ : Q₁.torus ≅ Q₂.torus`, `φ_K` its base change and `E_i =
normalizedSplitChevalleyApartment hv hH Q_i`.

- `normalizedSplitChevalleyApartment_transport_eq`: `E₁.transport φ_K (𝟙) _ = E₂`, by uniqueness
  of split apartment classes (`KPApartmentData.eq_of_isMaximalTorus_of_isSplitTorus`);
  `normalizedSplitChevalleyApartment_transport_mem`: hence the transport of each point of `E₁`
  lies in `E₂`, and `κ = E₁.reducedBuildingTransportEquivOfMem φ_K (𝟙) _ E₂ …` is defined.
- `torusCentralizerFactor_comp_representedTorusIso`: the factor of `B.S` through `Q₁.torus`,
  followed by `φ`, is the factor through `Q₂.torus` (both compose with the monomorphism
  `Q₂.inclusion` to `B.i`).
- `reducedBuildingTransportEquivOfMem_pinnedGaloisBuildingExtension`: for all `x`,

  `κ (B.pinnedGaloisBuildingExtension hv hH Q₁ hj₁ hjc₁ x) =
    B.pinnedGaloisBuildingExtension hv hH Q₂ hj₂ hjc₂ x`.

Proof: by `existsUnique_pinnedGaloisBuildingExtension` for `Q₂` it suffices that `κ ∘ F₁` is
injective and satisfies `IsGaloisScalarExtension` for `Q₂`. Equivariance follows from that of
`F₁` and `reducedBuildingTransportEquivOfMem_smul`. The apartment chart is the comparison
`apartmentTransportAffineEquivOfMem` composed with the chart `α₁` of `F₁`
(`reducedBuildingTransportEquivOfMem_apartmentMap`). Its translates are computed with
`apartmentTransportAffineEquivOfMem_mk_vadd`,
`cocharacterRealCongr_baseChange_scalarExtensionDirection` and the factor identity. Its values
are transports of values of `α₁`, which are Galois fixed, and transport commutes with the Galois
action (`galoisAction_transportEquiv_baseChange`).
