# Lattice points and normalizer elements acting on charts

This module, `Langlands.Geometry.Building.Admissible.ApartmentEmbedding.ChartTranslation`, has
the algebraic identities about charts `v ↦ h · (φ_* v + y₀)` (`ValuationBuildingData.chartTranslate`)
used in the proof of KP Proposition 14.4.1(1). All declarations are in the namespace
`Langlands.Geometry.Building.ValuationBuildingData`.

## Contents

Notation: `B_G`, `B_M` are valuation building data for `G` and `M`, with maximal split tori `S`
and `S'`. `e_M : G ⟶ M` is a homomorphism, and `IsChartTorusMap B_G B_M e_M 1 h φ` says that
`B_G.i ≫ e_M = φ ≫ B_M.i ≫ Ad(h)`: the apartment `h · A(S')` has a torus that contains `S`
through `φ`. For a cocharacter `c`, `c(ϖ)` is `CocharacterUniformizer.latticeSection`.

| Lean name | Content |
| --- | --- |
| `localFieldOrder_uniformizerUnit` | The chosen uniformizer has order `1` |
| `map_latticeSection` | `f(c(ϖ)) = (c ≫ f)(ϖ)` for a homomorphism of tori `f` |
| `translation_latticeSection` | `B.translation (c(ϖ)) = (-1) ⊗ c` in `V(S)`. `B.translation = −ω_Z : Z(F) → V(S)` lifts KP's translation `ν`, whose value `ν(z) = [B.translation z]` lies in the translation space `V(S)/V(S)^Φ` of the apartment. So `ν(c(ϖ)) = [(-1) ⊗ c]` |
| `latticeSection_smul_apartmentMap` | `c(ϖ) ∈ S(F)` acts on `A(S)` as translation by `ν(c(ϖ)) = [(-1) ⊗ c]` |
| `chartTranslate_add` | `h · (φ_*(v + w) + y₀) = h · (φ_* w + (φ_* v + y₀))` |
| `chartTranslate_zero` | The translate by `0` is `h · y₀` |
| `smul_chartTranslate` | `g · (h · (φ_* v + y₀)) = (g h) · (φ_* v + y₀)` |
| `IsChartTorusMap.comp_eq` | The defining identity of `IsChartTorusMap` at `g = 1` |
| `IsChartTorusMap.map_map` | `e_M(s) = h · φ(s) · h⁻¹` for `s ∈ S(F)` |
| `IsChartTorusMap.latticeSection_smul_chartTranslate` | `e_M(c(ϖ))` acts on the chart by `v ↦ v + (-1) ⊗ c` |
| `groupHom_comp'` | `CommGroupScheme.groupHom` preserves composition |
| `IsChartTorusMap.normalizer` | For `n ∈ N_G(S)(F)`, the chart at `e_M(n) h` with torus map `σ_n⁻¹ ≫ φ` is again a chart through which `S` acts; `σ_n = normalizingAut B_G.i n` is the automorphism of `S` induced by `n` |
| `cocharacterMapReal_normalizer_smul` | `(σ_n⁻¹ ≫ φ)_* (n · v) = φ_* v` |
| `normalizer_smul_chartTranslate` | `e_M(n) · (h · (φ_* v + y₀)) = (e_M(n) h) · ((σ_n⁻¹ ≫ φ)_* (n · v) + y₀)` |

## Proofs as implemented

- `translation_latticeSection` applies
  `IntegerValuationBuildingData.translation_cocharacterCentralizerPoint` to
  `IntegerValuationBuildingData.ofLocal B` and the uniformizer. It then rewrites with
  `ofLocal_translation`, `IntegerValuation.order_normalized` and
  `localFieldOrder_uniformizerUnit`.
- `latticeSection_smul_apartmentMap` combines this with the action of the centralizer on the
  apartment, `centralizer_smul_apartmentMap`, and with `B.centralizer.comp_eq`.
- `IsChartTorusMap.latticeSection_smul_chartTranslate` conjugates by `h` (`map_map`), moves
  `c(ϖ)` to `(c ≫ φ)(ϖ) ∈ S'(F)` (`map_latticeSection`), and applies
  `latticeSection_smul_apartmentMap` in `A(S')`.
- `IsChartTorusMap.normalizer` is a computation with morphisms (a `calc` chain). It uses
  `isNormalizingPoint_normalizingAut` (`B_G.i ≫ Ad(n) = σ_n ≫ B_G.i`) and
  `comp_innerIso_hom_comp` (`e_M ≫ Ad(e_M(n)) = Ad(n) ≫ e_M`).
- `cocharacterMapReal_normalizer_smul` is checked on pure tensors with `normalizerAction_tmul`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`, proof of Proposition 14.4.1
(printed pp.498–499):

- "The action of `S(k)` on `A(T, M)` is via translations by `−ω_S`". This is
  `IsChartTorusMap.latticeSection_smul_chartTranslate`, for the lattice points `c(ϖ)`.
- "`n : A(T, M) → A(nTn⁻¹, M)` is an affine transformation whose derivative is `Ad(n)`", with
  the commutative square relating `ι_{S,T}` and `ι_{S,nTn⁻¹}`. This is
  `IsChartTorusMap.normalizer` together with `normalizer_smul_chartTranslate`.
