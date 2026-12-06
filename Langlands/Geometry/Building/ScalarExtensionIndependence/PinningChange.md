# The quasi-split scalar extension for two pinnings over one splitting field

Let `k ⊆ ℓ ⊆ K` with `ℓ/k` finite separable and `K/k`, `K/ℓ` finite Galois. Let `Q₁`, `Q₂` be
Galois-compatible pinnings over the same field `K` whose tori represent the centralizer of the
maximal split torus of `B` (`hj_i`, `hjc_i`), and let `C₁`, `C₂` be building data of `G ×ₖ ℓ`
with `a_i`, `ha_i`, `hCa_i` as in `quasiSplitFiniteSeparableExtension`, and with an isomorphism
`e : C₁.S ≅ C₂.S` and `h : C₁.i ≫ 𝟙 = e ≫ C₂.i`.

## Statement

`quasiSplitFiniteSeparableExtension_torusChange`: for every `x : B.ReducedBuilding`,

`C₁.buildingComparison C₂ e (Iso.refl _) h (θ₁ x) = θ₂ x`,

where `θ_i` is the embedding of
`quasiSplitFiniteSeparableExtension hv hH Q_i B hj_i hjc_i C_i a_i ha_i hCa_i`.

## Proof

Write `Φ` for the building comparison of `C₁` with `C₂`, `F_i` for the pinned extension of
`Q_i`, `tr_i` for the transport of the normalized split apartment `E_i` of `Q_i` to the
iterated base change `(G ×ₖ ℓ) ×_ℓ K`, and `A₂` for the transported class of `E₂`. By
`quasiSplitFiniteSeparableExtension_factorization'` there are injective maps `H_i` with charts
`β_i` and `H_i ∘ θ_i = tr_i ∘ F_i`. Let `φ = representedTorusIso hj₁ hj₂ : Q₁.torus ≅ Q₂.torus`
and let `κ` be the transport of buildings from `E₁` to `E₂` along its base change `φ_K` (module
`PinnedTorusChange`); there `κ ∘ F₁ = F₂` is proved.

The main step is `H₂ ∘ Φ = tr₂ ∘ κ ∘ tr₁⁻¹ ∘ H₁` as maps from the building of `C₁` to the
building of `A₂`. It follows from the uniqueness lemma `eq_of_isGaloisScalarExtension_of_torus_eq`
for `C₁` and the restricted pinning `Q₂.baseChangeTower ℓ`. The centralizer of `C₁.S` is
represented by `(Q₂.inclusion)_ℓ`: since `C₁.i = e ≫ C₂.i`, its centralizer is that of `C₂.i`
(`torusCentralizer_iso_comp`), which is represented by `baseChange_represents` for `C₂`. Let
`s` be the factor of `C₁.S` through `(Q₂.torus)_ℓ`; it equals `e` followed by the factor of
`C₂.S`, and it equals the factor of `C₁.S` through `(Q₁.torus)_ℓ` followed by `φ_ℓ` (each time,
both sides compose with the monomorphism `(Q₂.inclusion)_ℓ` to `C₁.i`).

- `H₂ ∘ Φ`: equivariance from `buildingComparison_smul` and the equivariance of `H₂`; chart
  `β₂ ∘ apartmentComparison` (`buildingComparison_apartmentMap`); translates by
  `apartmentComparison_mk_vadd`, the affine property of `β₂` and
  `scalarExtensionDirection_cocharacterRealCongr`; values fixed because those of `β₂` are.
- `tr₂ ∘ κ ∘ tr₁⁻¹ ∘ H₁`: equivariance as in `SplittingFieldChange`, with
  `reducedBuildingTransportEquivOfMem_smul` for `κ`; chart: the apartment transports and the
  comparison `apartmentTransportAffineEquivOfMem` applied to `β₁`; translates by
  `apartmentTransportEquiv_symm_vadd`, `apartmentTransportAffineEquivOfMem_mk_vadd`,
  `apartmentTransportEquiv_mk_vadd` and `torusTowerIso_baseChange_scalarExtensionDirection`;
  values fixed by `galoisAction_tower_fixed_iff`, `galoisAction_transportEquiv_baseChange` and
  `galoisAction_transportEquiv_symm_fixed` applied to the fixed values of `β₁`.

Then `H₂ (Φ (θ₁ x)) = tr₂ (κ (tr₁⁻¹ (tr₁ (F₁ x)))) = tr₂ (F₂ x) = H₂ (θ₂ x)`, and `H₂` is
injective.
