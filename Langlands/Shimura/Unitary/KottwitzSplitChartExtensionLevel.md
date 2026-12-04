# The extension level of a split chart in factor coordinates

Let `c` be an unramified chart of the unitary similitude group `G` of `(A, σ)` above a prime
`p`, and `D` a test datum for `c`. `D` carries an unramified extension `L` of `ℚ_p`, with
arithmetic Frobenius `φ`, an embedding `e_L : L → ℚ̄_p` with `e_L ∘ φ = Fr⁻¹ ∘ e_L` for the
geometric Frobenius `Fr` of `ℚ̄_p` (`FrobeniusExtension.arithmetic`), and a geometric chart
`C = D.geometric`. The extension level `D.extensionSubgroup` is `integralLevel C e_L`: the
points `δ ∈ G(L)` whose geometric coordinates `pointMatrices C e_L δ i`, and those of `δ⁻¹`,
are integral at every label `i : K → ℂ` (`KottwitzLocalTestDatum`).

Assume `n > 0` and that every place of `E` above `p` splits in `K`. The module
`KottwitzSplitChartNormFibre` writes `δ` through its multiplier and its components
`upperFactor D hsplit w δ ∈ GL_n(K_w ⊗[ℚ_p] L)` at the upper places `w`, on which the twist
acts by `factorFrobenius D w = 1 ⊗ φ`. This module expresses membership in the extension level
through these components. The coordinates of `K_w ⊗ L` in the factor field of
`KottwitzSplitChartFactorConcordance` then turn the condition into integrality of
coordinates.

## Labels of a place

- `algEquiv_mem_geometricIntegers_iff`: automorphisms of `ℚ̄_p` over `ℚ_p` preserve
  integrality, because they preserve the valuation (`padicAlgCl_valuation_algEquiv`).
- `placeLabel p θ w`: a chosen complex embedding `i` of `K` whose place above `p`
  (`harrisPlace p θ i`) is `w` (`harrisPlace_placeLabel`). Every place is such a place
  (`harrisPlace_surjective`).
- `labelAlgHom C hn i h`: the place embedding `ι_i : K_{w_i} → ℚ̄_p` of the chart
  (`placeAlgHom`), transported along an equality `h : w_i = w` of places to a homomorphism
  `K_w → ℚ̄_p`. `labelAlgHom_mem_iff`: it detects integrality, by `GeometricChart.integers`.
- `placeLabelAlgHom C hn w`: the embedding `labelAlgHom` at the chosen label of `w`, with
  `placeLabelAlgHom_mem_iff`.

## Labels and the Frobenius twist

- `pointMatrices_eq_factorTensorEmbedding`: the geometric coordinate of `g ∈ G(L)` at a label
  `i` over `w` is the corresponding entry of the chart of `g` at `w`, mapped to `ℚ̄_p` by
  `factorTensorEmbedding`, `k ⊗ l ↦ ι_i(k) e_L(l)`. This is
  `extensionChart_map_placeTensorEmbedding`.
- `changeCoefficients_frobenius_embedding`: changing coefficients by `φ`, then by `e_L`, then
  by `Fr`, is changing coefficients by `e_L`, because `Fr ∘ e_L ∘ φ = e_L`.
- `pointMatrices_frobeniusPerm`: the coordinate of `δ` at the label `frobeniusPerm K p θ i`,
  the label whose `p`-adic embedding is `Fr ∘ θ ∘ i`, is `Fr` applied to the coordinate of the twist `φ(δ)` at `i`. By the
  previous item, the coordinates of `δ` are those of `φ(δ)` with coefficients changed by `Fr`.
  The chart transforms such a change of coefficients by `Fr` on the entries and by
  `frobeniusPerm` on the labels (`GeometricChart.coordinates_galois`,
  `GeometricChart.galoisCMEmbeddingPerm_frobenius`).
- `pointMatrices_frobeniusPerm_pow`: the same for the `r`-th powers, by induction.
- `upperFactor_twist_iterate`: the entries of the `w`-component of `φ^r(δ)` are
  `(1 ⊗ φ)^r` applied to those of `δ`, by iterating `upperFactor_twist`.
- `geometricFrobenius_pow_factorTensorEmbedding`: combining the three previous items,
  `Fr^r` applied to `factorTensorEmbedding` (at the chosen label of `w`) of `(1 ⊗ φ)^r` of an
  entry of the `w`-component of `δ` is the coordinate of `δ` at the label
  `frobeniusPerm^r (placeLabel p θ w)`.

## The extension level

`mem_extensionSubgroup_iff`: `δ` lies in `D.extensionSubgroup` if and only if

- for every upper place `w`, every `r : ℕ` and all `a, b`, the elements
  `factorTensorEmbedding D w (placeLabelAlgHom C hn w) ((1 ⊗ φ)^r (x_{ab}))` are integral in
  `ℚ̄_p`, where `x` is the `w`-component of `δ`, and likewise for `δ⁻¹`; and
- `e_L(ν(δ))` and `e_L(ν(δ⁻¹))` are integral.

By `mem_integralLevel_iff_upper` (`KottwitzSplitChartCoordinates`) membership is integrality at
the labels over upper places together with the multiplier condition. Every label over an upper
place `w` is `frobeniusPerm^r` of the chosen label of `w` for some `r`, because the Frobenius
orbits of the labels are the fibres of the place map when `K` is unramified at `p`
(`frobeniusOrbitsArePlaces_of_isUnramifiedAt`, applied with `D.cmUnramified`).
`geometricFrobenius_pow_factorTensorEmbedding` identifies the coordinates at these labels with
the elements above up to `Fr^r`, which preserves integrality.

## Coordinates in the factor field

For `e : K_w → ℚ̄_p` over the chart's base field, `factorField D w e` is the compositum
`L'_w` of `e(K_w)` and `e_L(L)` in `ℚ̄_p`, a `p`-adic field. `factorProjection D w e` is the
surjection `K_w ⊗ L → L'_w`, and `factorFieldVal` its inclusion in `ℚ̄_p`.

- `extension_mem_integers_iff`, `factorField_mem_integers_iff`: an element of `L`
  (respectively `L'_w`) is integral for the canonical data of the `p`-adic field exactly when
  its image in `ℚ̄_p` is integral. A `ℚ_p`-embedding into `ℚ̄_p` computes the canonical norm
  (`norm_padicAlgHom_eq`), and the integers are the elements of canonical norm at most one
  (`PadicField.TopologicalData.canonicalNorm_le_one_iff_mem_integers`).
- `factorField_algEquiv_mem_integers_iff`: automorphisms of `L'_w` over `K_w` preserve its
  integers, by the same two facts.
- `factorFrobeniusOver_pow_apply`: the powers of `factorFrobeniusOver D w` (over
  `splitPlaceField w`) and of `factorFrobenius D w` (over `K_w`) agree.
- `forall_factorTensorEmbedding_mem_iff`: let `cc : K_w ⊗ L ≃ (L'_w)^{m+1}` be twisted
  coordinates with `cc x i = factorProjection((1 ⊗ φ)^i x)`, shift
  `cc((1 ⊗ φ)x)_i = cc(x)_{i+1}` for `i < m` and wrap `cc((1 ⊗ φ)x)_m = τ(cc(x)_0)` for an
  automorphism `τ` of `L'_w` over `K_w`. These are the properties provided by
  `exists_factorCoordinates_concordance`. Then `factorTensorEmbedding D w e ((1 ⊗ φ)^r z)` is
  integral in `ℚ̄_p` for every `r` if and only if every coordinate `cc z i` is integral in
  `L'_w`. For each `r` there is an index `i` such that `factorProjection((1 ⊗ φ)^r x)` is
  integral exactly when `cc x i` is, for all `x`. This follows by induction on `r` from the
  shift and wrap relations and the previous item.

## Sources

The module follows no specific published proof. It combines the Library's descriptions of the
level (`integralLevel`, `KottwitzLocalTestDatum`), of the Galois action on geometric
coordinates (`GeometricChart.coordinates_galois`, `KottwitzGeometricDescent`) and of the
Frobenius orbits on labels (`frobeniusOrbitsArePlaces_of_isUnramifiedAt`,
`KottwitzFrobeniusOrbits`).
