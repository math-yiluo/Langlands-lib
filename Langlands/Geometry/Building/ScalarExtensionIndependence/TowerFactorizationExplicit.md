# The factorization of the quasi-split scalar extension with explicit base changes

This module restates `quasiSplitFiniteSeparableExtension_factorization` (module
`TowerFactorization`) in the form used for comparisons: the torus and inclusion of the
restricted pinning `P.baseChangeTower ℓ` are written as the explicit base changes
`(P.torus)_ℓ` and `(P.inclusion)_ℓ`, the affine property of the chart holds at every point, and
the image property is replaced by Galois fixedness of the values. It also provides a uniqueness
lemma for maps satisfying the Galois characterization in this form.

## Statements

- `GaloisCompatiblePinningData.baseChangeTower_torus`: the torus of `P.baseChangeTower ℓ` is
  `(P.torus)_ℓ` (`rfl`); `baseChangeTower_inclusion_heq`: its inclusion is `(P.inclusion)_ℓ`.
- `eq_of_isGaloisScalarExtension_of_torus_eq`: for a finite Galois `K/k`, a pinning `P` over `K`,
  building data `B`, a torus `T` equal to `P.torus` with an inclusion `t` equal to
  `P.inclusion` (up to `HEq`), representing the centralizer of `B.S`, a valuation `w` of `K`
  equal to the normalized prolonged valuation, and any apartment class `A` of `T_K` for `w`: two
  injective maps `B.ReducedBuilding → A.ReducedBuilding` that satisfy `IsGaloisScalarExtension`
  (with the factor `torusCentralizerFactor B.i hj` and the ramification index of `K/k`) are
  equal. After substituting the equalities this is `existsUnique_pinnedGaloisBuildingExtension`.
- `towerTransport_apartmentMap_injective`: the apartment map of the tower transport of the
  normalized split apartment of `P` is injective (`KPApartmentData.apartmentMap_injective` for
  the split maximal torus of `P.baseChangeTower ℓ`).
- `towerTorus_isSplitTorus`: `((P.torus)_ℓ)_K` is a split torus.
- `baseChange_represents`: the centralizer of the maximal split torus of `C` is represented by
  `(P.inclusion)_ℓ` (this is `baseChangeTower_represents`).
- `quasiSplitFiniteSeparableExtension_factorization'`: there are an injective map `H` from the
  building of `C` to the building of the tower transport of the normalized split apartment of
  `P`, and an apartment chart `β`, such that `H` is equivariant for `rationalExtend ℓ K`, `H`
  is `β` on the apartment, every value of `β` is fixed by `Aut_ℓ(K)`,

  `β (w + x) = e(K/ℓ) · scalarExtensionDirection K s w + β x`

  for every point `x` of the apartment of `C` and `w ∈ V(C.S)`, where
  `s = torusCentralizerFactor C.i (baseChange_represents …)`, and
  `H (θ x) = D.reducedBuildingTransportEquiv e f hsq (B.pinnedGaloisBuildingExtension x)`.

## Proof

`quasiSplitFiniteSeparableExtension_factorization'` is obtained from
`quasiSplitFiniteSeparableExtension_factorization`: the values of `β` lie in its image, which is
the set of `Aut_ℓ(K)`-fixed points, and the affine property at the Chevalley point extends to
every point by `KPApartmentData.vadd_of_basepoint`.
