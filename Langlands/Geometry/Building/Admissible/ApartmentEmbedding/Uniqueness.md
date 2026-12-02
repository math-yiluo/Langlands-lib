# Uniqueness of equivariant embeddings of an apartment

This module, `Langlands.Geometry.Building.Admissible.ApartmentEmbedding.Uniqueness`, proves the
uniqueness half of KP Proposition 14.4.1(1): two `V(S) ⋊ N_G(S)(F)`-equivariant embeddings
`A(S) → B(M)` whose images meet are equal. Declarations are in the namespace
`Langlands.Geometry.Building.ApartmentEmbedding`.

## Contents

| Lean name | Content |
| --- | --- |
| `exists_chart_of_isNormalizerApartmentEmbedding hΦ z` | For `Φ` with `IsNormalizerApartmentEmbedding B_G B_M e_M Φ` and `z ∈ A(S)`, there is a chart `(h, φ, y)` with `IsChartTorusMap B_G B_M e_M 1 h φ` and `Φ([v] + z) = h · (φ_* v + y)` for all `v ∈ V(S)` |
| `eq_of_isNormalizerApartmentEmbedding hm R hΦ hΦ' hne` | Given a chart metric `hm` on `B(M)` and reflection representatives `R` for the relative roots of `(G, S)`, two maps `Φ, Φ'` with `IsNormalizerApartmentEmbedding` whose ranges meet are equal |

## Proof as implemented

`exists_chart_of_isNormalizerApartmentEmbedding` unpacks the field `apartment` of
`IsNormalizerApartmentEmbedding`: `Φ = h · a` with `a([v] + z) = [φ_* v] + a(z)`. Take
`y = a(z)`.

`eq_of_isNormalizerApartmentEmbedding`. Let `Φ z₁ = Φ' z₂`.

1. Take charts of `Φ` at `z₁` and of `Φ'` at `z₂`. They agree at `0`, so they agree everywhere
   (`IsChartMetric.chartTranslate_eq`, module `ChartAgreement`).
2. Hence `Φ z = Φ' ((z₂ - z₁) + z)` for all `z ∈ A(S)`: write `z = [v] + z₁`.
3. Let `t = z₂ - z₁`. For `n ∈ N_G(S)(F)`, step 2 and the equivariance of `Φ` and `Φ'` (field
   `map_smul`) give
   `Φ' (t + n · z₁) = Φ (n · z₁) = e_M(n) · Φ z₁ = e_M(n) · Φ' (t + z₁) = Φ' (n · (t + z₁))`.
   The last term is `Φ' (n · t + n · z₁)` (`KPApartmentData.smul_vadd`). Injectivity of `Φ'`
   gives `n · t = t`.
4. By `eq_zero_of_forall_translationAction_eq R` (module `RootAnnihilator`), `t = 0`, so
   `Φ = Φ'`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`, Proposition 14.4.1 and its
proof (printed pp.498–499). Part (1) asserts that sending an embedding to its image is a
bijection onto `[B(M)_S/V(S/A_G)]^{N_G(S)(k)}`, and part (2) of the proof uses "the unique
`N_G(S)(k)`-equivariant isomorphism of affine spaces over `V(S/A_G)`". This module gives the
injectivity of the bijection, in the form stated by
`Langlands.Geometry.Building.NormalizerApartmentEmbeddingStatement` (images that meet). Step 1
replaces KP's appeal to the `V(S/A_G)`-action on `B(M)_S` (Proposition 9.7.2(1)). Step 4 is the
uniqueness of an equivariant isomorphism of affine spaces.
